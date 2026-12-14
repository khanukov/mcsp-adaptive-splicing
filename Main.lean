import Source

namespace Adaptive
open Finset
open scoped Classical
noncomputable section
variable {N n m b L : ℕ} {Q : Type} [Fintype Q]

def widthAt (n m : ℕ) := m/(512*n^2)
def limitAt (N n b : ℕ) := N*b/(4096*n)
def Window (N n m : ℕ) := 0 < n ∧ 2097152*n^3 ≤ m ∧ 64*n*m ≤ N

theorem bounds (h : Window N n m) :
    4096*n ≤ widthAt n m ∧ widthAt n m ≤ m ∧
    16*widthAt n m*(13*n^2+4*n) ≤ m ∧ m < 1024*n^2*widthAt n m := by
  obtain ⟨hn,lo,_⟩ := h
  have h₁ : 4096*n ≤ widthAt n m := by
    unfold widthAt
    rw [Nat.le_div_iff_mul_le (by positivity)]
    linarith only [lo]
  have r := Nat.div_mul_le_self m (512*n^2)
  have p := Nat.lt_div_mul_add (a := m) (by positivity : 0 < 512*n^2)
  unfold widthAt at *
  have pp : 1 ≤ m/(512*n^2) := by omega
  have h₂ := Nat.mul_le_mul_left (m/(512*n^2)) (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  have h₃ := Nat.mul_le_mul_left (n^2) pp
  refine ⟨h₁,Nat.div_le_self _ _,?_,?_⟩
  · linarith only [r,h₂,Nat.zero_le ((m/(512*n^2))*n^2)]
  · linarith only [p,h₃]

theorem loss_small (hn : 0 < n) (hb : 4096*n ≤ b)
    (h : 4096*n ≤ N) :
    2 * loss (limitAt N n b+N) N b (16*b) (3*n) n < N := by
  let U := (limitAt N n b+N)/b
  let V := N/(16*b)
  have L : limitAt N n b * (4096*n) ≤ N*b := Nat.div_mul_le_self _ _
  have u : U * b ≤ limitAt N n b + N := Nat.div_mul_le_self _ _
  have v : V * (16*b) ≤ N := Nat.div_mul_le_self _ _
  have ub : 4096*n*U ≤ 2*N := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b by omega)
    linarith only [L,Nat.mul_le_mul_left (4096*n) u,Nat.mul_le_mul_left N hb]
  have vb : 4096*n*V ≤ N := by
    linarith only [v,Nat.mul_le_mul_right V hb,Nat.zero_le (b*V)]
  change 2*((6*(3*n)+n)+(11*(3*n)+n)*(2*(U+V))+(3*n+b)*(2*V)) < N
  linarith only [ub,vb,v,h,hn]

theorem description_bound (hn : 0 < n) (hm : 0 < m) (size : n+m+2 ≤ 2^n) :
    descriptions n m ≤ 2^(6*n*m) := by
  let r := n+m+2
  have e : 1+3*r^2 ≤ 2^(4*n) := by
    have sr := Nat.pow_le_pow_left size 2
    have h₁ : 1+3*r^2 ≤ 4*r^2 := by
      have hp : 0 < r^2 := by unfold r; positivity
      omega
    apply h₁.trans
    have two : 4 ≤ 2^(2*n) := by
      exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ 2*n by omega)
    apply (Nat.mul_le_mul two sr).trans
    rw [← pow_mul,← pow_add]
    exact le_of_eq (by congr 1; omega)
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left e m) size).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith only [Nat.le_mul_of_pos_right n hm,Nat.zero_le n]

theorem spreadTail {S : Type} [Fintype S] (M : Machine Q) (A : Address (2^n) n)
    (q : Fintype.card Q ≤ 2^n) (hn : 0 < n)
    (lo : 4096*n ≤ b) (hi : b ≤ m) (sp : 64*n*m ≤ 2^n)
    (sound : ∀ y, accepts M y → y ∈ yes A m)
    (X : S → Word (2^n)) (h : Spread X (16*b) (Fintype.card S)) :
    #{s | fast M (limitAt (2^n) n b) (X s)} * 2^n ≤ Fintype.card S := by
  let R := 2^n
  have hm : 0 < m := by omega
  have mn : 64*m ≤ 2^n := by
    linarith only [sp,Nat.le_mul_of_pos_left m hn]
  have bp : 0 < b := by omega
  have r4 : 4096*n ≤ 2^n := by omega
  have r3 : 3 ≤ R := by unfold R; omega
  have rle : R ≤ 2^(3*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have time : limitAt R n b + R + 1 ≤ 2^(3*n) := by
    have ub : limitAt R n b ≤ R*R := (Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_left _ (show b ≤ R by unfold R; omega))
    rw [pow_mul']
    change _ ≤ R^3
    have e := Nat.mul_le_mul_left R r3
    have e' := Nat.mul_le_mul_left (R^2) r3
    linarith only [ub,e,e',r3]
  have width : Width Q (limitAt R n b + R) R b (3*n) :=
    ⟨q.trans rle,time,by omega,by unfold R at *; omega,r3.trans rle⟩
  apply lowerTail width bp (by positivity : 0 < 16*b) sound h
  have ub := (yesSize A m).trans (description_bound hn hm (by omega))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ub)
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold R
  linarith only [loss_small hn lo r4,sp,Nat.zero_le (n*m),hn,r4]

theorem formalTail (M : Machine Q) (A : Address (2^n) n)
    (q : Fintype.card Q ≤ 2^n) (h : Window (2^n) n m)
    (sound : ∀ y, accepts M y → y ∈ yes A m) :
    ∃ X : (Fin (16*widthAt n m) → GaloisField 2 n) → Word (2^n),
      (∀ a, X a ∈ yes A m) ∧
      #{s | fast M (limitAt (2^n) n (widthAt n m)) (X s)} * 2^n ≤
        Fintype.card (Fin (16*widthAt n m) → GaloisField 2 n) := by
  obtain ⟨lo,hi,sz,_⟩ := bounds h
  obtain ⟨hn,_,sp⟩ := h
  obtain ⟨X,hx,s⟩ := source A hn sz
  refine ⟨X,hx,spreadTail M A q hn lo hi sp sound X ?_⟩
  have hc : Fintype.card (GaloisField 2 n) = 2^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n hn.ne'
  simpa only [Fintype.card_fun,Fintype.card_fin,hc] using s

omit [Fintype Q] in
theorem extractWitness {S : Type} [Fintype S] [Nonempty S]
    (M : Machine Q) (A : Address (2^n) n) (hn : 0 < n)
    (correct : ∀ y, accepts M y ↔ y ∈ yes A m)
    (X : S → Word (2^n)) (yesX : ∀ s, X s ∈ yes A m)
    (few : #{s | fast M (limitAt (2^n) n b) (X s)} * 2^n ≤ Fintype.card S) :
    ∃ y ∈ yes A m, accepts M y ∧
      ∀ t a, Run M y t a → 2^n*b < t*(4096*n) := by
  let L := limitAt (2^n) n b
  have slow : ∃ s, ¬fast M L (X s) := by
    apply Classical.byContradiction
    intro no
    have all : ∀ s, fast M L (X s) := by simpa using no
    have e : (univ.filter fun s => fast M L (X s)) = univ := filter_true_of_mem (fun s _ => all s)
    rw [e, card_univ] at few
    have pos := Fintype.card_pos (α := S)
    exact (Nat.not_le_of_lt (lt_mul_of_one_lt_right pos (Nat.one_lt_two_pow hn.ne'))) few
  obtain ⟨s,slow⟩ := slow
  refine ⟨X s,yesX s,(correct _).mpr (yesX s),?_⟩
  intro t a r
  have lt : L < t := lt_of_not_ge fun le => slow ⟨t,le,a,r⟩
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp lt

-- The only source-specific obligation for an improved time bound is membership.
theorem transfer {S : Type} [Fintype S] [Nonempty S]
    (M : Machine Q) (A : Address (2^n) n)
    (q : Fintype.card Q ≤ 2^n) (hn : 0 < n)
    (lo : 4096*n ≤ b) (hi : b ≤ m) (sp : 64*n*m ≤ 2^n)
    (correct : ∀ y, accepts M y ↔ y ∈ yes A m)
    (X : S → Word (2^n)) (yesX : ∀ s, X s ∈ yes A m)
    (h : Spread X (16*b) (Fintype.card S)) :
    ∃ y ∈ yes A m, accepts M y ∧
      ∀ t a, Run M y t a → 2^n*b < t*(4096*n) :=
  extractWitness M A hn correct X yesX
    (spreadTail M A q hn lo hi sp (fun y => (correct y).mp) X h)

-- No assumptions on the existence of independent sources, circuits or rank decompositions.
theorem mcsp (M : Machine Q) (A : Address (2^n) n)
    (q : Fintype.card Q ≤ 2^n) (h : Window (2^n) n m)
    (correct : ∀ y, accepts M y ↔ y ∈ yes A m) :
    ∃ y ∈ yes A m, accepts M y ∧
      ∀ t a, Run M y t a → 2^n * m < 4194304*n^3*t := by
  obtain ⟨X,yesX,few⟩ := formalTail M A q h (fun y => (correct y).mp)
  obtain ⟨lo,_,_,ub⟩ := bounds h
  have hn := h.1
  let b := widthAt n m
  obtain ⟨y,hy,ha,hl⟩ := extractWitness M A hn correct X yesX few
  refine ⟨y,hy,ha,?_⟩
  intro t a r
  have mul : 2^n*b < t*(4096*n) := hl t a r
  apply lt_trans (Nat.mul_lt_mul_of_pos_left ub (by positivity))
  change 2^n * (1024*n^2*b) < _
  linarith only [Nat.mul_lt_mul_of_pos_left mul (show 0 < 1024*n^2 by positivity)]
end
end Adaptive
