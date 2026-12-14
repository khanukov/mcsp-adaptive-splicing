import Selector

/-! Finite, explicit bounds for increasing binary order. -/
namespace Adaptive
open Finset
open scoped Classical
noncomputable section

variable {n g m : ℕ} {Q : Type} [Fintype Q]

def roundCount (n m : ℕ) := m / (64*n^2)
def rowWidth (n m g : ℕ) := g * roundCount n m * 2^(Nat.log 2 n) / 32

theorem manyBlocks (h : Window (2^n) n m) :
    32768*n ≤ roundCount n m := by
  have hn := h.1
  unfold roundCount
  rw [Nat.le_div_iff_mul_le (by positivity)]
  linarith only [h.2.1]

theorem rowParams (h : Window (2^n) n m) (hn : 8 ≤ n) (gp : 0 < g) (gn : g ≤ n) :
    4096*n ≤ rowWidth n m g ∧ rowWidth n m g ≤ m ∧
    32*rowWidth n m g ≤ g * roundCount n m * 2^(Nat.log 2 n) ∧
    m*g < 16384*n*rowWidth n m g := by
  let P := 2^(Nat.log 2 n)
  let r := roundCount n m
  let b := rowWidth n m g
  have pn : P ≤ n := Nat.pow_log_le_self 2 (by omega)
  have np : n ≤ P*2 := by
    simpa only [P,pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have rp : 262144 ≤ r := by
    have : 32768*n ≤ r := manyBlocks h
    omega
  have lb : 4096*n ≤ b := by
    change 4096*n ≤ g*r*P / 32
    rw [Nat.le_div_iff_mul_le (by decide)]
    have ge := Nat.mul_le_mul_right P (rp.trans (Nat.le_mul_of_pos_left r gp))
    linarith only [np,ge]
  have rb : r*(64*n^2) ≤ m := Nat.div_mul_le_self _ _
  have cap : b*32 ≤ g*r*P := Nat.div_mul_le_self _ _
  have hi : b ≤ m := by
    have ge := Nat.mul_le_mul_right r (Nat.mul_le_mul gn pn)
    linarith only [ge,rb,cap,Nat.zero_le b]
  refine ⟨lb,hi,by rw [mul_comm]; exact cap,?_⟩
  have pn' : 0 < n := by omega
  have ur : m < r*(64*n^2)+64*n^2 := Nat.lt_div_mul_add (by positivity)
  have ub : g*r*P < b*32+32 := Nat.lt_div_mul_add (by decide)
  have ls : m < 128*n^2*r := by
    linarith only [ur,Nat.le_mul_of_pos_right (n^2) (show 0 < r by omega)]
  have us : g*r*P < 64*b := by omega
  change m*g < 16384*n*b
  linarith only [Nat.mul_lt_mul_of_pos_right ls gp,
    Nat.mul_le_mul_left (n*r*g) np, Nat.mul_lt_mul_of_pos_left us pn']

theorem strongTail (M : Machine Q) (q : Fintype.card Q ≤ 2^n)
    (h : Window (2^n) n m) (hn : 8 ≤ n)
    (gp : 0 < g) (gn : g ≤ n) (gr : 2^g ≤ roundCount n m)
    (sound : ∀ y, accepts M y → y ∈ yes (ordinary n) m) :
    ∃ X : (Fin (g * roundCount n m) → GaloisField 2 n) → Word (2^n),
      (∀ a, X a ∈ yes (ordinary n) m) ∧
      #{s | fast M (limitAt (2^n) n (rowWidth n m g)) (X s)} * 2^n ≤
        Fintype.card (Fin (g * roundCount n m) → GaloisField 2 n) := by
  obtain ⟨B,u,hu⟩ := fieldBasis n h.1
  obtain ⟨lo,hi,cap,_⟩ := rowParams h hn gp gn
  have pn := Nat.pow_log_le_self 2 h.1.ne'
  have sz : 64*n^2*roundCount n m ≤ m := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  refine ⟨rowTable B pn,smallRows hu pn gn gr sz,?_⟩
  exact rowSound M _ q h.1 lo hi h.2.2 sound _ (by positivity) pn cap (rowIndependent B pn _)

theorem strongFinite (M : Machine Q) (q : Fintype.card Q ≤ 2^n)
    (h : Window (2^n) n m) (hn : 8 ≤ n)
    (gp : 0 < g) (gn : g ≤ n) (gr : 2^g ≤ roundCount n m)
    (correct : ∀ y, accepts M y ↔ y ∈ yes (ordinary n) m) :
    ∃ y ∈ yes (ordinary n) m, accepts M y ∧
      ∀ t a, Run M y t a → 2^n * m * g < 67108864*n^2*t := by
  obtain ⟨X,yesX,few⟩ := strongTail M q h hn gp gn gr (fun y => (correct y).mp)
  obtain ⟨y,hy,ha,hl⟩ := extractWitness M _ h.1 correct X yesX few
  refine ⟨y,hy,ha,?_⟩
  intro t a r
  have sn := (rowParams h hn gp gn).2.2.2
  have hp := h.1
  linarith only [Nat.mul_lt_mul_of_pos_left sn (by positivity : 0 < 2^n),
    Nat.mul_lt_mul_of_pos_left (hl t a r) (by positivity : 0 < n)]

example : Window (2^64) 64 (64^7) ∧ 2^6 ≤ roundCount 64 (64^7) := by
  unfold Window roundCount
  norm_num

end
end Adaptive
