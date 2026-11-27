# The longest identity prefix for the Zhan–Bie cyclic-pattern stack

[![Verification](https://github.com/m18964038698-glitch/zhan-bie-cyclic-stack-prefix/actions/workflows/verify.yml/badge.svg)](https://github.com/m18964038698-glitch/zhan-bie-cyclic-stack-prefix/actions/workflows/verify.yml)

A human-readable proof and Lean 4 formalization of **Conjecture 2** in
Alex Zhan and Stella Bie, *Cyclic-Pattern-Avoiding Stacks*, INTEGERS 26 (2026),
article A15. The machine is a **single consecutive cyclic-[123]-avoiding stack
run once**, not an arbitrary-subsequence stack or a two-stack composition.

## Result

Let $m=\lfloor n/2\rfloor$. Among all output permutations produced from
permutations of $1,\ldots,n$, the unique output maximizing its common prefix
with the identity permutation is

$$T_n=(1,2,\ldots,m,\ n,n-1,\ldots,m+1).$$

For $n\ge3$, its longest identity-prefix length is exactly $m$.
For $n=0,1,2$, the optimum length is $n$. Uniqueness concerns the **output
permutation**, not its input preimages.

For example, $n=6$ gives the unique optimal output $(1,2,3,6,5,4)$, attained by
the input $(4,1,5,2,6,3)$.

## Proof and code

| Material | Location |
|---|---|
| Complete Chinese proof, including upper bound, uniqueness, and attainability | [docs/01_完整证明.md](docs/01_完整证明.md) |
| Attribution, distinction from other conjectures, and research process | [docs/02_出处与研究日志.md](docs/02_出处与研究日志.md) |
| Stack semantics and symbolic proof for arbitrary length | [formal/Prefix.lean](formal/Prefix.lean) |
| Literal maximization statement and usual common-prefix length | [formal/Audit.lean](formal/Audit.lean) |
| Exact finite checks using two implementations | [verify.py](verify.py) |
| Archived local proof-checking evidence | [evidence/original/](evidence/original/) |

The argument bounds the number of low entries by the available preceding high
entries. Equality constrains the order of the high entries and determines the
tail of the output. An explicit alternating input achieves the bound. The proof
is symbolic for every length; finite enumeration is a separate error check.

The final Lean declaration is `ZhanBie2.literal_conjecture_two`. Its type states
the maximum over the whole permutation image, including actual attainability,
as an equivalence with the exact target formula. `ZhanBie2.optimum_length`
separately checks the small-length exceptions.

## Reproduce

Python 3.8+, no third-party packages:

```sh
python3 verify.py --max-n 9
```

This exhausts every input permutation for lengths 1 through 9. Through length 7
it also checks a second implementation that inspects all consecutive triples.
`--max-n 10` repeats the larger archived finite check but takes longer. Finite
agreement alone is not a proof for arbitrary $n$. Do not use `python -O`.

For Lean, install Git, Python 3, and [Elan](https://github.com/leanprover/elan):

```sh
cd formal
lake exe cache get Mathlib.Data.List.Sort Mathlib.Data.List.Range
lake env python3 ../scripts/check_lean.py
```

Lean is pinned to **4.31.0** and mathlib to
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. The checker recompiles `Prefix`
and `Audit` with `--trust=0` and warnings treated as errors, then replays both
with Lean's official `leanchecker`. The guarded axiom audit permits only
`propext`, `Classical.choice`, and `Quot.sound`. This replay is not an independent
implementation of a proof assistant.

`lake build ZhanBieTwo` is the normal Lake build alternative. On Windows, use
`python` instead of `python3` if needed.

## Original source and related work

- Zhan–Bie paper: [journal PDF](https://math.colgate.edu/~integers/aa15/aa15.pdf),
  [DOI record](https://doi.org/10.5281/zenodo.18154216). Conjecture 2 is on page 11;
  the consecutive-pattern convention matters.
- [Exact Consecutive Cyclic-Stack Fibres](https://www.trureturing.org/research/zhan-bie-cyclic-stack-preimages/)
  studies the preimage counts connected with Conjectures 3 and 4. Its related
  high/low observation is acknowledged in the research note. This project does
  not claim those counting results as its own, and the Lean proof imports
  mathlib rather than that external proof project.

Source metadata and search snapshots are under [references/](references/).
The original external PDF and cropped image are linked rather than redistributed.

This is AI-assisted mathematical research, shared for inspection and
reproduction. It is not a claim of journal peer review or guaranteed worldwide
priority. Issues pointing out proof errors or reproduction problems are welcome.
If you find the work useful or interesting, please consider starring the project.
