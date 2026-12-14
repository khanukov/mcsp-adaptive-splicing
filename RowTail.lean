import Grid
namespace Adaptive
open Finset
open scoped Classical
noncomputable section
variable {Q S : Type} {N b k L d D m n P K : ℕ} {M : Machine Q}
    [Fintype Q] [Fintype S] {A : Finset (Word N)} {X : S → Word N}
theorem rowFinite (width : Width Q (L+N) N b (3*n)) (hb : 0 < b) (hk : 0 < k)
    (run : ∀ s, fast M L (X s))
    (sound : ∀ y, accepts M y → y ∈ A)
    (posP : 0 < P) (pn : P ≤ n) (cap : 2*k ≤ K*P)
    (sp : rowSpread X P K D)
    (sparse : A.card * 2^loss (L+N) N b k (3*n) d < 2^N) :
    Fintype.card S * 2^d ≤ D := by
  choose p hp using fun s => padded (run s)
  choose off ho using fun s => offset hb (hp s).1
  have wid : Width (Q := Q) (L+N) N b (3*n) := width
  apply localTail (c := fun s => paint (L+N) N k (off s) (p s)) hp
    (fun y a r => sound y (original r.1))
    (fun z s => (cost (3*n) k (off s) (p s) z,serial k (off s) (X s) (p s) z))
    (fun z s low => sp _ (cheapRows (hp s) (off s) z posP pn hk cap low))
    (fun z _ => serial_bound wid z) (fun z s u e =>
       serial_sound (hp s).1 (hp u).1 (congrArg Prod.snd e.symm)) _
    (fun s => total_cost (hp s) hk (ho s)) sparse
  simp only [Color,Region,Fintype.card_prod,Fintype.card_fin,pow_add]
  have h := Nat.mul_le_mul (Nat.mul_le_mul width.time width.input)
    (le_trans (Nat.le_succ N) width.input)
  apply Nat.mul_le_mul_right
  apply h.trans
  simp only [← pow_add]
  exact le_of_eq (by congr 1; omega)

-- The sample space here contains *all* seeds. Multiplicities are retained.
theorem rowTail (width : Width Q (L+N) N b (3*n)) (hb : 0 < b) (hk : 0 < k)
    (sound : ∀ y, accepts M y → y ∈ A)
    (posP : 0 < P) (pn : P ≤ n) (cap : 2*k ≤ K*P)
    (sp : rowSpread X P K (Fintype.card S))
    (sparse : A.card * 2^loss (L+N) N b k (3*n) d < 2^N) :
    #{s | fast M L (X s)} * 2^d ≤ Fintype.card S := by
  let F := univ.filter fun s => fast M L (X s)
  let Y := fun s : ↥F => X s.val
  have sub : rowSpread Y P K (Fintype.card S) := by
    intro J hj v
    apply le_trans _ (sp J hj v)
    apply Nat.mul_le_mul_right
    apply card_le_card_of_injOn Subtype.val
    · exact fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
    exact fun _ _ _ _ e => Subtype.ext e
  have h := rowFinite width hb hk (fun s : ↥F => (mem_filter.mp s.property).2)
    sound posP pn cap sub sparse
  rw [Fintype.card_coe] at h
  exact h
theorem rowSound {S : Type} [Fintype S] (M : Machine Q) (A : Address (2^n) n)
    (q : Fintype.card Q ≤ 2^n) (hn : 0 < n)
    (lo : 4096*n ≤ b) (hi : b ≤ m) (sp : 64*n*m ≤ 2^n)
    (sound : ∀ y, accepts M y → y ∈ yes A m)
    (X : S → Word (2^n)) (hp : 0 < P) (pn : P ≤ n) (cap : 32*b ≤ K*P)
    (h : rowSpread X P K (Fintype.card S)) :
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
  apply rowTail width bp (by positivity : 0 < 16*b) sound hp pn (by linarith only [cap] : 2*(16*b) ≤ K*P) h
  have ub := (yesSize A m).trans (description_bound hn hm (by omega))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ub)
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold R
  linarith only [loss_small hn lo r4,sp,Nat.zero_le (n*m),hn,r4]

end
end Adaptive
