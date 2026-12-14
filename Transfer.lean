import Asymptotic

/-! Public interfaces separating the proved lower bounds from prospective improvements. -/
namespace Adaptive
open Finset
open scoped Classical

variable {Q : Type} [Fintype Q] {n N m b : ℕ}

-- This theorem has an explicit circuit membership premise. Neither of the two
-- unconditional asymptotic theorems calls it.
theorem fixedSeedTransfer (M : Machine Q) (A : Address (2^n) n)
    (q : Fintype.card Q ≤ 2^n) (hn : 0 < n)
    (lo : 4096*n ≤ b) (hi : b ≤ m) (sp : 64*n*m ≤ 2^n)
    (correct : ∀ y, accepts M y ↔ y ∈ yes A m)
    (B : Basis (Fin n) Bit (GaloisField 2 n)) (j : Fin n)
    (compile : ∀ seed : Fin (16*b) → GaloisField 2 n, table B A j seed ∈ yes A m) :
    ∃ y ∈ yes A m, accepts M y ∧
      ∀ t a, Run M y t a → 2^n*b < t*(4096*n) :=
  transfer M A q hn lo hi sp correct _ compile (independent B A j (16*b))

-- The finite enumeration of the YES set coincides with construction in ≤ m steps.
theorem yes_iff (A : Address N n) (x : Word N) :
    x ∈ yes A m ↔ ∃ j ≤ m, ∃ s, Build (init A) j s ∧ (fun i => bit (x i)) ∈ s := by
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp hv
    refine ⟨m,le_rfl,s,reachable.mp hs,?_⟩
    simpa only [bit_read] using (show v ∈ s from h)
  · rintro ⟨j,le,s,g,h⟩
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨s,reachable.mpr (g.pad le),h⟩,
      funext fun i => read_bit (x i)⟩

-- An inhabited parameter window, checked by integer reduction.
example : Window (2^64) 64 (2^40) := by unfold Window; decide
example : Window (2^64) 64 (64^7) := by unfold Window; decide
end Adaptive
