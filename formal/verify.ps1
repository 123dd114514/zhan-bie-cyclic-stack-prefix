# PowerShell 7+. If the pinned packages are already available, no network is needed.
[CmdletBinding()]
param([string]$MathlibRoot,[string]$LeanBin,[switch]$InLake)
$ErrorActionPreference='Stop'
$pin='fabf563a7c95a166b8d7b6efca11c8b4dc9d911f'
if(-not $InLake){
  if($LeanBin){$b=(Resolve-Path -LiteralPath $LeanBin).Path; $env:PATH=$b+[IO.Path]::PathSeparator+$env:PATH; $env:LEAN_SYSROOT=Split-Path $b}
  $ctx=if($MathlibRoot){(Resolve-Path -LiteralPath $MathlibRoot).Path}else{$PSScriptRoot}
  $dep=if($MathlibRoot){$ctx}else{Join-Path $ctx '.lake/packages/mathlib'}
  $rev=& git -C $dep rev-parse HEAD; if($LASTEXITCODE -ne 0 -or $rev.Trim() -ne $pin){throw 'Wrong mathlib revision'}
  $shell=(Get-Process -Id $PID).Path
  Push-Location -LiteralPath $ctx
  try {& lake env $shell -NoProfile -File $PSCommandPath -InLake; $ret=$LASTEXITCODE}finally{Pop-Location}
  exit $ret
}
$build=Join-Path $PSScriptRoot 'checked'; [IO.Directory]::CreateDirectory($build)|Out-Null
$env:LEAN_PATH=$build+[IO.Path]::PathSeparator+$env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
  "Started: $([DateTimeOffset]::Now.ToString('o'))"; "Project: $PSScriptRoot"; "mathlib: $pin"
  $ver=& lean --version; if($LASTEXITCODE -ne 0 -or $ver -notmatch 'version 4\.31\.0,' -or $ver -notmatch '68218e876d2a38b1985b8590fff244a83c321783'){throw "Wrong Lean: $ver"}; $ver
  foreach($m in @('Prefix','Audit')){
    $src=Join-Path $PSScriptRoot "$m.lean"
    "Source SHA-256 $m.lean = $((Get-FileHash -LiteralPath $src).Hash.ToLowerInvariant())"
    & lean -R $PSScriptRoot -DwarningAsError=true -o (Join-Path $build "$m.olean") $src
    if($LASTEXITCODE -ne 0){throw "Compile failed: $m"}; "lean $m exit 0"
  }
  foreach($m in @('Prefix','Audit')){
    & leanchecker -v $m
    if($LASTEXITCODE -ne 0){throw "Kernel replay failed: $m"}; "leanchecker $m exit 0"
  }
  "Completed: $([DateTimeOffset]::Now.ToString('o'))"; 'PASS: both source files compiled and both module replays succeeded.'
}finally{Pop-Location}
