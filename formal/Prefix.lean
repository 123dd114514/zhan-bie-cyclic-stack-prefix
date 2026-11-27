import Mathlib.Data.List.Sort
import Mathlib.Data.List.Range

/-! One pass of the consecutive cyclic [123]-avoiding stack, top first. -/
namespace ZhanBie2

def bad (x a b : ℕ) : Prop := (x<a ∧ a<b) ∨ (b<x ∧ x<a) ∨ (a<b ∧ b<x)
instance (x a b : ℕ) : Decidable (bad x a b) := by unfold bad; infer_instance

/-- How many stack entries must be popped before x can be pushed. -/
def cuts (x : ℕ) : List ℕ → ℕ
  | a::b::s => if bad x a b then cuts x (b::s) + 1 else 0
  | _ => 0

def run : List ℕ → List ℕ → List ℕ
  | [], s => s
  | x::w, s => s.take (cuts x s) ++ run w (x :: s.drop (cuts x s))

def IdWord (n : ℕ) := List.range' 1 n
def image (n : ℕ) (y : List ℕ) : Prop := ∃ w : List ℕ, w.Perm (IdWord n) ∧ run w [] = y

def target (n : ℕ) := IdWord (n/2) ++ (List.range' (1+n/2) (n - n/2)).reverse

theorem run_perm (w s : List ℕ) : (run w s).Perm (w++s) := by
  induction w generalizing s with
  | nil => simp [run]
  | cons x w ih =>
    apply List.perm_iff_count.mpr; intro a
    have h := (ih (x :: s.drop (cuts x s))).count_eq a
    have h' := congrArg (List.count a) (List.take_append_drop (cuts x s) s)
    simp only [run, List.count_append, List.cons_append, List.count_cons] at *
    omega

private theorem run_mem (w s : List ℕ) (x : ℕ) : x ∈ run w s ↔ x ∈ w ∨ x ∈ s := by
  simpa only [List.mem_append] using (run_perm w s).mem_iff (a := x)

private theorem resident (w s : List ℕ) : s.Sublist (run w s) := by
  induction w generalizing s with
  | nil => exact List.Sublist.refl _
  | cons x w ih =>
    let d := cuts x s
    have h := ((List.sublist_cons_self x (s.drop d)).trans (ih (x::s.drop d))).append_left (s.take d)
    change s.Sublist (s.take d ++ run w (x::s.drop d))
    simpa only [List.take_append_drop] using h

private theorem pop {x a b : ℕ} (w s : List ℕ) (h : bad x a b) :
    run (x::w) (a::b::s) = a :: run (x::w) (b::s) := by simp [run, cuts, h]
private theorem push {x a b : ℕ} (w s : List ℕ) (h : ¬bad x a b) :
    run (x::w) (a::b::s) = run w (x::a::b::s) := by simp [run, cuts, h]

private theorem cuts_short (x : ℕ) (s : List ℕ) (hs : s ≠ []) : cuts x s < s.length := by
  match s with
  | [] => contradiction
  | [_] => simp [cuts]
  | a::b::t =>
    have h := cuts_short x (b::t) (by simp)
    rw [cuts]; split
    · simp at *; omega
    · simp

private theorem last_kept (w s : List ℕ) (z : ℕ) : ∃ q, run w (s++[z]) = q++[z] := by
  induction w generalizing s with
  | nil => exact ⟨_,rfl⟩
  | cons x w ih =>
    let c := cuts x (s++[z])
    have hc : c ≤ s.length := by
      have h := cuts_short x (s++[z]) (by simp); change cuts x (s++[z]) ≤ _; simp at h; omega
    obtain ⟨q,hq⟩ := ih (x::s.drop c)
    refine ⟨(s++[z]).take c ++ q, ?_⟩
    change (s++[z]).take c ++ run w (x::(s++[z]).drop c) = _
    rw [List.drop_append_of_le_length hc, ← List.cons_append, hq, List.append_assoc]

/-- Pairwise condition forced by the identity prefix: before each low entry only
strictly smaller entries are allowed. It imposes no order on the highs. -/
def Good (k : ℕ) (out : List ℕ) := out.Pairwise (fun a b => k<b ∨ a<b)
private theorem after_push {k x : ℕ} {w s : List ℕ} (hg : Good k (run (x::w) s)) :
    Good k (run w (x::s.drop (cuts x s))) := (List.pairwise_append.mp hg).2.1

private theorem top_rule {k a b : ℕ} {w s : List ℕ} (hg : Good k (run w (a::b::s))) : k<b ∨ a<b := by
  have h := List.Pairwise.sublist (resident w (a::b::s)) hg
  exact (List.pairwise_cons.mp h).1 b (by simp)

/-- A high sitting on top cannot pop ahead of a low in the unprocessed input. -/
private theorem keep {k H x z : ℕ} {s w : List ℕ} (hH : k<H) (hz : z≤k) (hin : z ∈ x::w)
    (hg : Good k (run (x::w) (H::s))) : cuts x (H::s) = 0 := by
  cases h : cuts x (H::s) with
  | zero => rfl
  | succ c =>
    have hh := (List.pairwise_append.mp hg).2.2
    have hz' : z ∈ run w (x::(H::s).drop (cuts x (H::s))) := by
      apply (run_mem ..).mpr
      rcases List.mem_cons.mp hin with he | hw
      · exact Or.inr (List.mem_cons.mpr (.inl he))
      · exact Or.inl hw
    have ht : H ∈ (H::s).take (cuts x (H::s)) := by simp [h]
    have := hh H ht z hz'; omega

private theorem low_push {k H a : ℕ} {s w : List ℕ} (hH : k<H) (ha : a≤k)
    (hg : Good k (run (a::w) (H::s))) : run (a::w) (H::s) = run w (a::H::s) := by
  have h := keep hH ha (List.mem_cons_self (a := a) (l := w)) hg
  simp [run, h]

private theorem no_two {k H a b : ℕ} {s w : List ℕ} (hH : k<H) (ha : a≤k) (hb : b≤k)
    (hg : Good k (run (a::b::w) (H::s))) : False := by
  rw [low_push hH ha hg] at hg
  by_cases hba : b<a
  · rw [pop w s (show bad b a H by unfold bad; omega)] at hg
    have hm : b ∈ run (b::w) (H::s) := (run_mem ..).mpr (.inl (by simp))
    have := (List.pairwise_cons.mp hg).1 b hm; omega
  · rw [push w s (show ¬bad b a H by unfold bad; omega)] at hg
    have := top_rule hg; omega

/-- Highs minus lows, as a signed integer. -/
def bal (k : ℕ) : List ℕ → ℤ
  | [] => 0
  | x::w => (if k<x then 1 else -1) + bal k w

/-- For a high at the head of a processing block there is at most one subsequent
low per remaining high, plus the single slot owned by the current high. -/
private theorem quota {k H : ℕ} (xs s : List ℕ) (hH : k<H)
    (hg : Good k (run xs (H::s))) : -1 ≤ bal k xs := by
  match xs with
  | [] => simp [bal]
  | a::r =>
    by_cases ha : k<a
    · have h := quota r _ ha (after_push hg)
      simp [bal, ha]; omega
    · cases r with
      | nil => simp [bal,ha]
      | cons b w =>
        by_cases hb : k<b
        · rw [low_push hH (by omega) hg] at hg
          have h := quota w _ hb (after_push hg)
          simp [bal, ha,hb]; omega
        · exact False.elim (no_two hH (by omega) (by omega) hg)
termination_by xs.length

/-- Ignore the lows; no order of this word is imposed by `Good`. -/
def highs (k : ℕ) (w : List ℕ) := w.filter (fun a => decide (k<a))
private abbrev Desc (s : List ℕ) := s.Pairwise (· ≥ ·)

private theorem higher {y H : ℕ} {s : List ℕ} (h : H≤y) (hs : Desc (H::s)) : Desc (y::H::s) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,hs⟩; intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact h
  · exact ((List.pairwise_cons.mp hs).1 a ha).trans h

private theorem high_push {H y : ℕ} (s w : List ℕ) (hh : H≤y) (hs : Desc (H::s)) :
    run (y::w) (H::s) = run w (y::H::s) := by
  cases s with
  | nil => simp [run, cuts]
  | cons b s =>
    have h := (List.pairwise_cons.mp hs).1 b (by simp)
    apply push; unfold bad; omega

private theorem filled_gt {k H a y : ℕ} {s w : List ℕ} (ha : a≤k) (hy : k<y)
    (hg : Good k (run (y::w) (a::H::s))) : H<y := by
  by_contra! h
  rw [push w s (show ¬bad y a H by unfold bad; omega)] at hg
  have := top_rule hg; omega

/-- If there is at most one unused high slot overall, the surviving high stack is
forced to remain descending. Each recursive call consumes at least one input. -/
private theorem ordered_suffix {k H : ℕ} (xs s : List ℕ) (hH : k<H)
    (hs : Desc (H::s)) (hbal : bal k xs ≤ 0) (hg : Good k (run xs (H::s))) :
    Desc (highs k (run xs (H::s))) := by
  match xs with
  | [] => exact hs.filter _
  | a::r =>
    by_cases ha : k<a
    · -- The slot after H is empty. Therefore a must itself be followed by a low.
      cases r with
      | nil => simp [bal,ha] at hbal
      | cons b w =>
        have hag := after_push hg
        by_cases hb : k<b
        · have hq := quota w _ hb (after_push hag)
          simp [bal,ha,hb] at hbal; omega
        · have hk := keep hH (show b≤k by omega) (show b∈a::b::w by simp) hg
          have he : run (a::b::w) (H::s) = run (b::w) (a::H::s) := by
            rw [run, hk]; rfl
          rw [he] at hg ⊢
          have hinc : H≤a := by
            by_contra! h
            rw [pop w s (show bad b a H by unfold bad; omega)] at hg
            have hm : b ∈ run (b::w) (H::s) := (run_mem ..).mpr (.inl (by simp))
            have := (List.pairwise_cons.mp hg).1 b hm; omega
          apply ordered_suffix (b::w) (H::s) ha (higher hinc hs) _ hg
          simp only [bal,if_pos ha,if_neg hb] at hbal ⊢; omega
    · -- H is followed by a low. The next letter, if present, must be a bigger high.
      have he := low_push hH (show a≤k by omega) hg
      cases r with
      | nil =>
        rw [he]; change Desc (highs k (a::H::s))
        simpa [highs,ha] using (show Desc (highs k (H::s)) from hs.filter _)
      | cons b w =>
        by_cases hb : k<b
        · rw [he] at hg ⊢
          have hinc := filled_gt (show a≤k by omega) hb hg
          rw [pop w s (show bad b a H by unfold bad; omega), high_push s w (Nat.le_of_lt hinc) hs] at hg ⊢
          have hbal' : bal k w ≤ 0 := by simp [bal,ha,hb] at hbal; omega
          have hrest := ordered_suffix w (H::s) hb (higher (Nat.le_of_lt hinc) hs) hbal' (List.pairwise_cons.mp hg).2
          simpa [highs, ha] using hrest
        · exact False.elim (no_two hH (by omega) (by omega) hg)
termination_by xs.length

private theorem split_range {n k : ℕ} (hk : k≤n) :
    IdWord n = IdWord k ++ List.range' (1+k) (n-k) := by
  unfold IdWord; rw [List.range'_append_1, Nat.add_sub_of_le hk]

private theorem hi_range {k j t : ℕ} (h : k<j) (hx : t ∈ List.range' j l) : k<t := by
  have hh := List.mem_range'_1.mp hx; omega
private theorem low_range {k t : ℕ} (h : t ∈ IdWord k) : t≤k := by
  have hh := List.mem_range'_1.mp h; omega

private theorem bal_spec (k : ℕ) (w : List ℕ) :
    bal k w = 2*(↑(highs k w).length : ℤ) - (↑w.length : ℤ) := by
  induction w with
  | nil => simp [bal, highs]
  | cons a w ih =>
    by_cases hh : k<a <;> simp [bal, highs, hh] at * <;> omega

private theorem highs_id (k : ℕ) : highs k (IdWord k) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha; have hh := low_range ha; simp; omega

private theorem highs_self {k : ℕ} {s : List ℕ} (h : ∀ v∈s, k<v) : highs k s = s := by
  apply List.filter_eq_self.mpr; intro a ha; simpa using h a ha

private theorem bal_perm {n k : ℕ} {w : List ℕ} (hk : k≤n) (hw : w.Perm (IdWord n)) :
    bal k w = (n : ℤ)-2*k := by
  have hn : w.length = n := by simpa [IdWord] using hw.length_eq
  have h := (hw.filter (fun a => decide (k<a))).length_eq
  change (highs k w).length = (highs k (IdWord n)).length at h
  rw [split_range hk] at h
  have filt : highs k (IdWord k ++ List.range' (1+k) (n-k)) = List.range' (1+k) (n-k) := by
    unfold highs; rw [List.filter_append, show (IdWord k).filter _ = [] from highs_id k,
                      show (List.range' (1+k) (n-k)).filter _ = _ from highs_self (fun _ ht => hi_range (by omega) ht)]
    rfl
  rw [filt, List.length_range'] at h
  rw [bal_spec, h, hn]; omega

private theorem first_is_high {k x : ℕ} {r : List ℕ} (hg : Good k (run (x::r) []))
    (has : ∃ a ∈ run (x::r) [], k<a) : k<x := by
  obtain ⟨q,hq⟩ := last_kept r [] x
  change run r [x] = q++[x] at hq
  have he : run (x::r) [] = q++[x] := by simpa [run,cuts] using hq
  rw [he] at hg has
  obtain ⟨a,hm,ha⟩ := has
  by_contra! hx
  have hm' : a∈q := by simpa [show a≠x by omega] using hm
  have := (List.pairwise_append.mp hg).2.2 a hm' x (by simp)
  omega

private theorem suffix_perm {n k : ℕ} {q : List ℕ} (hk : k≤n)
    (hp : (IdWord k ++ q).Perm (IdWord n)) : q.Perm (List.range' (1+k) (n-k)) := by
  rw [split_range hk] at hp
  exact (List.perm_append_left_iff _).mp hp

private theorem good_output {n k : ℕ} {q : List ℕ} (hk : k≤n)
    (hp : (IdWord k ++ q).Perm (IdWord n)) : Good k (IdWord k ++ q) := by
  have ht (a) (ha : a∈q) : k<a := hi_range (by omega) ((suffix_perm hk hp).subset ha)
  apply List.pairwise_append.mpr
  refine ⟨(List.pairwise_lt_range' (s := 1) (n := k)).imp (fun h => .inr h), ?_, ?_⟩
  · apply List.pairwise_of_forall_mem_list; intro a _ b hb; exact Or.inl (ht b hb)
  · intro a _ b hb; exact Or.inl (ht b hb)

private theorem output_perm {n : ℕ} {w : List ℕ} (h : w.Perm (IdWord n)) :
    (run w []).Perm (IdWord n) := (by simpa using run_perm w [] : (run w []).Perm w).trans h

private theorem has_high {n k : ℕ} {w : List ℕ} (hn : k<n) (hw : w.Perm (IdWord n)) :
    ∃ a ∈ run w [], k<a := by
  refine ⟨n, (output_perm hw).mem_iff.mpr ?_, hn⟩
  apply List.mem_range'_1.mpr; omega

/-- A prefix achieved by any permutation input cannot require more low slots than highs. -/
theorem prefix_bound {n k : ℕ} {y : List ℕ} (hy : image n y) (hk : k<n)
    (hp : (IdWord k).IsPrefix y) : 2*k≤n := by
  obtain ⟨w,hw,rfl⟩ := hy
  obtain ⟨q,hq⟩ := hp
  have hg : Good k (run w []) := by rw [← hq]; apply good_output hk.le; rw [hq]; exact output_perm hw
  cases w with
  | nil => have := hw.length_eq; simp [IdWord] at this; omega
  | cons x r =>
    have hx := first_is_high hg (has_high hk hw)
    have qq := quota r [] hx (by simpa [run,cuts] using hg)
    have hb := bal_perm hk.le hw; simp [bal,hx] at hb; omega

theorem only_at_half {n : ℕ} (hn : 0<n) {y : List ℕ} (hy : image n y)
    (hp : (IdWord (n/2)).IsPrefix y) : y = target n := by
  let k := n/2
  have hk : k<n := by dsimp [k]; omega
  obtain ⟨w,hw,rfl⟩ := hy
  obtain ⟨q,hq⟩ := hp
  change IdWord k ++ q = run w [] at hq
  have hpq : (IdWord k ++ q).Perm (IdWord n) := hq ▸ output_perm hw
  have hg : Good k (run w []) := hq ▸ good_output hk.le hpq
  have hqp := suffix_perm hk.le hpq
  have hhi : ∀ a ∈ q, k<a := fun _ ha => hi_range (by omega) (hqp.subset ha)
  have hdesc : Desc (highs k (run w [])) := by
    cases w with
    | nil => have := hw.length_eq; simp [IdWord] at this; omega
    | cons x r =>
      have hx := first_is_high hg (has_high hk hw)
      have bb := bal_perm hk.le hw; simp [bal,hx] at bb
      have dd : bal k r ≤ 0 := by dsimp [k] at bb ⊢; omega
      simpa [run,cuts] using ordered_suffix r [] hx (by simp) dd (by simpa [run,cuts] using hg)
  rw [← hq] at hdesc ⊢
  change IdWord k ++ q = IdWord k ++ (List.range' (1+k) (n-k)).reverse
  have hfl : highs k (IdWord k ++ q) = q := by
    unfold highs; rw [List.filter_append, show (IdWord k).filter _ = [] from highs_id k,
                      show q.filter _ = q from highs_self hhi]; rfl
  rw [hfl] at hdesc
  have dr : Desc (List.range' (1+k) (n-k)).reverse := List.pairwise_reverse.mpr
    ((List.pairwise_lt_range' (s := 1+k) (n := n-k)).imp (fun h => Nat.le_of_lt h))
  have e : q = (List.range' (1+k) (n-k)).reverse :=
    (hqp.trans (List.reverse_perm _).symm).eq_of_pairwise' hdesc dr
  rw [e]

/-- Alternate high, low, high, low; carry any final unpaired entries unchanged. -/
def weave : List ℕ → List ℕ → List ℕ
  | [], h => h
  | l::ls, [] => l::ls
  | l::ls, h::hs => h::l::weave ls hs

private theorem weave_perm (ls hs : List ℕ) : (weave ls hs).Perm (ls++hs) := by
  induction ls generalizing hs with
  | nil => simp [weave]
  | cons l ls ih =>
    cases hs with
    | nil => simp [weave]
    | cons h hs =>
      apply List.perm_iff_count.mpr; intro a; have e := (ih hs).count_eq a
      simp only [weave, List.cons_append, List.count_cons, List.count_append] at *; omega

private theorem onto_high {x : ℕ} (w s : List ℕ) (ds : Desc s) (lt : ∀ v∈s, v<x) :
    run (x::w) s = run w (x::s) := by
  cases s with
  | nil => simp [run,cuts]
  | cons v s => exact high_push s w (Nat.le_of_lt (lt v (by simp))) ds

private theorem onto_low {l h : ℕ} (w s : List ℕ) (hs : ∀ v∈s, v<h) (hlo : ∀ v∈s, l<v) :
    run (l::w) (h::s) = run w (l::h::s) := by
  cases s with
  | nil => simp [run,cuts]
  | cons v s =>
    have hv := hs v (by simp); have hv' := hlo v (by simp)
    apply push; unfold bad; omega

private theorem unwind {l h : ℕ} (ls hs s : List ℕ) (leN : ls.length ≤ hs.length)
    (lt : l<h) (hhi : ∀ v∈hs, h<v) :
    run (weave ls hs) (l::h::s) = l::run (weave ls hs) (h::s) := by
  cases hs with
  | nil => have he : ls=[] := by simpa using leN
           subst ls; rfl
  | cons y ys =>
    have hy := hhi y (by simp)
    have hb : bad y l h := by unfold bad; omega
    cases ls with
    | nil => exact pop ys s hb
    | cons x xs => exact pop (x::weave xs ys) s hb

private theorem weave_run {k : ℕ} (ls hs s : List ℕ)
    (hl : ∀ v∈ls, v≤k) (hh : ∀ v∈hs, k<v) (ho : hs.Pairwise (· < ·))
    (hst : ∀ v∈s, k<v) (ds : Desc s) (sep : ∀ a∈s, ∀ b∈hs, a<b)
    (hsize : ls.length≤hs.length ∧ hs.length≤ls.length+1) :
    run (weave ls hs) s = ls ++ hs.reverse ++ s := by
  induction ls generalizing hs s with
  | nil =>
    cases hs with
    | nil => rfl
    | cons h hs =>
      have he : hs=[] := by simpa using hsize.2
      subst hs; change run [h] s = _; rw [onto_high [] s ds (fun v hv => sep v hv h (by simp))]; simp [run]
  | cons l ls ih =>
    cases hs with
    | nil => simp at hsize
    | cons h hs =>
      have hLow := hl l (by simp); have hHigh := hh h (by simp)
      have prev : ∀v∈s, v<h := fun v hv => sep v hv h (by simp)
      have next := (List.pairwise_cons.mp ho).1
      have size' : ls.length ≤ hs.length ∧ hs.length ≤ ls.length+1 := by simpa using hsize
      change run (h::l::weave ls hs) s = _
      rw [onto_high _ _ ds prev, onto_low _ _ prev (fun v hv => lt_of_le_of_lt hLow (hst v hv)),
        unwind ls hs s size'.1 (lt_of_le_of_lt hLow hHigh) next]
      have ds' : Desc (h::s) := List.pairwise_cons.mpr ⟨fun v hv => (prev v hv).le,ds⟩
      have ss : ∀ v∈h::s, ∀ y∈hs, v<y := by
        intro v hv y hy; rcases List.mem_cons.mp hv with rfl|hv
        · exact next _ hy
        · exact sep _ hv _ (List.mem_cons.mpr (.inr hy))
      have hh' : ∀ v∈h::s, k<v := by
        intro v hv; rcases List.mem_cons.mp hv with rfl | hv
        · exact hHigh
        · exact hst _ hv
      rw [ih hs (h::s) (fun _ hv => hl _ (List.mem_cons.mpr (.inr hv)))
        (fun _ hv => hh _ (List.mem_cons.mpr (.inr hv))) (List.pairwise_cons.mp ho).2 hh' ds' ss size']
      simp [List.append_assoc]

/-- A symbolic preimage, with no upper bound on n. -/
theorem target_in_image (n : ℕ) : image n (target n) := by
  let k := n/2; let ls := IdWord k; let hs := List.range' (1+k) (n-k)
  have hk : k≤n := by dsimp [k]; omega
  refine ⟨weave ls hs, ?_, ?_⟩
  · have e : IdWord n = ls++hs := split_range hk
    rw [e]; exact weave_perm _ _
  · have size : ls.length≤hs.length ∧ hs.length≤ls.length+1 := by simp [ls,hs,IdWord,k]; omega
    have h := weave_run (k:=k) ls hs [] (fun _ hv => low_range hv)
      (fun _ hv => hi_range (by omega : k<1+k) hv) (List.pairwise_lt_range' (s:=1+k) (n:=n-k))
      (by simp) (by simp) (by simp) size
    simpa [ls,hs,k,target] using h

private theorem id_mono {j k : ℕ} (h : j≤k) : (IdWord j).IsPrefix (IdWord k) :=
  ⟨_,(split_range h).symm⟩
private theorem target_starts (n : ℕ) : (IdWord (n/2)).IsPrefix (target n) := ⟨_,rfl⟩

/-- Sharp length bound on every possible output, including a hypothetical identity output. -/
theorem sharp_bound {n k : ℕ} (hn : 3≤n) (hk : k≤n) {z : List ℕ} (hi : image n z)
    (h : (IdWord k).IsPrefix z) : k≤n/2 := by
  by_contra! hh
  have jn : n/2+1<n := by omega
  have := prefix_bound hi jn ((id_mono (show n/2+1≤k by omega)).trans h)
  omega

/-- y is an attainable output and matches every initial identity segment that any
attainable output matches. Since identity prefixes are nested, this is precisely
the longest-common-prefix criterion (not a comparison restricted to candidates). -/
def Best (n : ℕ) (y : List ℕ) : Prop := image n y ∧
  ∀ (z : List ℕ), image n z → ∀ k≤n, (IdWord k).IsPrefix z → (IdWord k).IsPrefix y

/-- Zhan--Bie, INTEGERS 26 (2026), A15, Conjecture 2, in both directions, all n. -/
theorem conjecture_two (n : ℕ) (y : List ℕ) : Best n y ↔ y = target n := by
  constructor
  · rintro ⟨hi,hall⟩
    by_cases hn : 0<n
    · exact only_at_half hn hi (hall _ (target_in_image n) (n/2) (by omega) (target_starts n))
    · have hn' : n=0 := by omega
      subst n; obtain ⟨w,hw,rfl⟩ := hi
      have e : w=[] := by have := hw.length_eq; simpa [IdWord] using this
      subst w; rfl
  · rintro rfl
    refine ⟨target_in_image n, ?_⟩
    intro z hi k hk hp
    by_cases hn : 3≤n
    · exact (id_mono (sharp_bound hn hk hi hp)).trans (target_starts n)
    · have e : target n = IdWord n := by
        rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl | rfl | rfl <;> decide
      rw [e]; exact id_mono hk

example : run [3,1,2,4] [] = [4,2,1,3] := by decide
#check @conjecture_two
#print axioms conjecture_two
/-- info: 'ZhanBie2.conjecture_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conjecture_two
end ZhanBie2