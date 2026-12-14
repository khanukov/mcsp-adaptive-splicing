import Uniform

/-! Choose one coefficient source before quantifying over the machines.
    Only soundness is needed to bound the fast mass. -/
namespace Adaptive
open Finset
open scoped Classical
noncomputable section

def Seed (n m : ℕ) := Fin (Nat.log 2 (roundCount n m) * roundCount n m) → GaloisField 2 n

instance (n m : ℕ) : Fintype (Seed n m) := by unfold Seed; infer_instance
instance (n m : ℕ) : Nonempty (Seed n m) := ⟨fun _ => 0⟩

theorem universalSource (n m : ℕ) (hn : 8 ≤ n)
    (lo : 2097152*n^3 ≤ m) (hi : 64*n*m ≤ 2^n) :
    ∃ X : Seed n m → Word (2^n), (∀ s, X s ∈ yes (ordinary n) m) ∧
      ∀ (Q : Type) [Fintype Q] (M : Machine Q), Fintype.card Q ≤ 2^n →
        (∀ y, accepts M y → y ∈ yes (ordinary n) m) →
        #{s | ∃ t a, Run M (X s) t a ∧ 268435456*n^2*t ≤ 2^n*m*Nat.log 2 m} * 2^n ≤
          Fintype.card (Seed n m) := by
  have h : Window (2^n) n m := ⟨by omega,lo,hi⟩
  obtain ⟨gp,gn,ub⟩ := logBudget h
  obtain ⟨lb,bh,cap,mg⟩ := rowParams h hn gp gn
  obtain ⟨B,u,hu⟩ := fieldBasis n h.1
  have pn := Nat.pow_log_le_self 2 h.1.ne'
  have sz : 64*n^2*roundCount n m ≤ m := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have rp : 0 < roundCount n m :=
    lt_of_lt_of_le (by have := h.1; positivity) (manyBlocks h)
  let X : Seed n m → Word (2^n) := rowTable B pn
  refine ⟨X,smallRows hu pn gn (Nat.pow_log_le_self 2 rp.ne') sz,?_⟩
  intro Q _ M q sound
  have few := rowSound M _ q h.1 lb bh hi sound X (by positivity) pn cap (rowIndependent B pn _)
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) few
  intro s hs
  obtain ⟨mem,t,a,path,short⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem,t,?_,a,path⟩
  by_contra! e
  have np := h.1
  have lt := (Nat.div_lt_iff_lt_mul (by positivity)).mp e
  linarith only [short,Nat.mul_le_mul_left (2^n*m) ub,
    Nat.mul_lt_mul_of_pos_left mg (by positivity : 0 < 2^n),
    Nat.mul_lt_mul_of_pos_left lt np]

end
end Adaptive
