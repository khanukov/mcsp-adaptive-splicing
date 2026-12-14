import Consequences

/-! A single numerical lower bound throughout the threshold window. -/
namespace Adaptive
variable {Q : Type} [Fintype Q] {n m : ℕ}

theorem logBudget (h : Window (2^n) n m) :
    0 < Nat.log 2 (roundCount n m) ∧ Nat.log 2 (roundCount n m) ≤ n ∧
    Nat.log 2 m ≤ 4 * Nat.log 2 (roundCount n m) := by
  let r := roundCount n m
  let g := Nat.log 2 r
  have hn := h.1
  have rp : 32768*n ≤ r := manyBlocks h
  have rp' : 8 ≤ r := by omega
  have h3 : 3 ≤ g := (Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num; exact rp'))
  have rm : r ≤ m := Nat.div_le_self _ _
  have mn : m ≤ 2^n :=
    (Nat.le_mul_of_pos_left m (by positivity : 0 < 64*n)).trans h.2.2
  refine ⟨by change 0 < g; omega,?_,?_⟩
  · exact (Nat.log_mono_right (b := 2) (rm.trans mn)).trans (Nat.log_pow (by decide) n).le
  have ur : m < r*(64*n^2)+64*n^2 := Nat.lt_div_mul_add (by positivity)
  have ls : m < 128*n^2*r := by
    linarith only [ur,Nat.le_mul_of_pos_right (n^2) (show 0 < r by omega)]
  have sq : 128*n^2 ≤ r^2 := by
    linarith only [Nat.pow_le_pow_left rp 2,Nat.zero_le (n^2)]
  have cube : m < r^3 := by
    rw [pow_succ]
    exact ls.trans_le (Nat.mul_le_mul_right r sq)
  have bound : m < 2^((g+1)*3) := by
    rw [pow_mul]
    exact cube.trans_le (Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le 3)
  have log := Nat.log_lt_of_lt_pow (by omega : m ≠ 0) bound
  change Nat.log 2 m ≤ 4*g
  omega

theorem uniformBound (M : Machine Q) (q : Fintype.card Q ≤ 2^n)
    (h : Window (2^n) n m) (hn : 8 ≤ n)
    (correct : ∀ y, accepts M y ↔ y ∈ yes (ordinary n) m) :
    ∃ y ∈ yes (ordinary n) m, accepts M y ∧
      ∀ t a, Run M y t a → 2^n * m * Nat.log 2 m < 268435456*n^2*t := by
  obtain ⟨gp,gn,ub⟩ := logBudget h
  have rp : 0 < roundCount n m :=
    lt_of_lt_of_le (by have := h.1; positivity) (manyBlocks h)
  obtain ⟨y,hy,ha,low⟩ := strongFinite M q h hn gp gn (Nat.pow_log_le_self 2 rp.ne') correct
  refine ⟨y,hy,ha,?_⟩
  intro t a path
  linarith only [low t a path,Nat.mul_le_mul_left (2^n*m) ub]

end Adaptive
