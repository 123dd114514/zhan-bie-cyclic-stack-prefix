import Prefix

namespace ZhanBie2

/-- Usual longest common prefix length; no reference to the target or the conjecture. -/
def common : List ℕ → List ℕ → ℕ
  | x::xs, y::ys => if x=y then common xs ys + 1 else 0
  | _, _ => 0

private theorem le_common (k : ℕ) (xs ys : List ℕ) :
    k≤common xs ys ↔ k≤xs.length ∧ (xs.take k).IsPrefix ys := by
  induction k generalizing xs ys with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => cases ys <;> simp [common]
    | cons x xs =>
      cases ys with
      | nil => simp [common]
      | cons y ys =>
        by_cases hh : x=y
        · subst y; simpa [common] using ih xs ys
        · simp [common,hh]

private theorem le_id_common {n k : ℕ} {y : List ℕ} :
    k≤common (IdWord n) y ↔ k≤n ∧ (IdWord k).IsPrefix y := by
  rw [le_common]; unfold IdWord; simp only [List.length_range']
  constructor <;> rintro ⟨hn,hp⟩ <;> refine ⟨hn,?_⟩
  · rwa [List.take_range'_of_length_ge hn] at hp
  · rwa [List.take_range'_of_length_ge hn]

/-- Numerical maximization and the prefix-order formulation agree on the whole image. -/
theorem best_iff_max (n : ℕ) (y : List ℕ) : Best n y ↔
    image n y ∧ ∀ z, image n z → common (IdWord n) z ≤ common (IdWord n) y := by
  constructor
  · rintro ⟨hi,hall⟩; refine ⟨hi,?_⟩; intro z hz
    obtain ⟨hk,hp⟩ := (le_id_common (n:=n) (k:=common (IdWord n) z) (y:=z)).mp (by rfl)
    exact le_id_common.mpr ⟨hk,hall z hz _ hk hp⟩
  · rintro ⟨hi,hall⟩; refine ⟨hi,?_⟩; intro z hz k hk hp
    exact (le_id_common.mp ((le_id_common.mpr ⟨hk,hp⟩).trans (hall z hz))).2

/-- Direct source-level statement: ordinary prefix length, the full permutation image,
the exact proposed output, and all n. The existential checks actual attainability. -/
theorem literal_conjecture_two (n : ℕ) (y : List ℕ) :
    ((∃ w : List ℕ, w.Perm (List.range' 1 n) ∧ run w [] = y) ∧
       ∀ z : List ℕ, (∃ w : List ℕ, w.Perm (List.range' 1 n) ∧ run w [] = z) →
         common (List.range' 1 n) z ≤ common (List.range' 1 n) y) ↔
    y = List.range' 1 (n/2) ++ (List.range' (1 + n/2) (n - n/2)).reverse :=
  (best_iff_max n y).symm.trans (conjecture_two n y)

/-- Small lengths have a different maximum prefix length, but the same target formula. -/
theorem optimum_length (n : ℕ) : common (IdWord n) (target n) = if n≤2 then n else n/2 := by
  by_cases hn : n≤2
  · rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl | rfl | rfl <;> decide
  · rw [if_neg hn]; apply Nat.le_antisymm
    · obtain ⟨hk,hp⟩ := (le_id_common (n:=n) (k:=common (IdWord n) (target n)) (y:=target n)).mp (by rfl)
      exact sharp_bound (by omega) hk (target_in_image n) hp
    · exact le_id_common.mpr ⟨by omega, ⟨_,rfl⟩⟩

#check @literal_conjecture_two
#check @optimum_length
#print axioms optimum_length
#print axioms literal_conjecture_two
/-- info: 'ZhanBie2.literal_conjecture_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_conjecture_two
end ZhanBie2
