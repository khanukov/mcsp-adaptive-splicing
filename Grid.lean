import Transfer
/-! A low-price fragment meets few aligned rows. Individual positions inside
    those rows can be selected arbitrarily. -/
namespace Adaptive
open Finset
open scoped Classical
noncomputable section
variable {Q Z S : Type} {N n T P k K b D m : ℕ}
    {a : Path Q} {M : Machine Q} {x : Word N}
    {c : Paint Z} {z : Z}

def rows (P : ℕ) (J : Finset (Fin N)) := J.image fun j => j.val / P
def rowSpread [Fintype S] (X : S → Word N) (P K D : ℕ) :=
  ∀ J : Finset (Fin N), (rows P J).card ≤ K → Marginal X D J

def borders (P T : ℕ) (a : Path Q) (c : Paint Z) (z : Z) :=
  (flips T (task c a) z).image fun t => a.p (t+1) / P

theorem constantRow (r : Full M x T a) {q : ℕ} (no : q ∉ borders P T a c z)
    {s t : ℕ} (st : s ≤ t) (ht : t < T)
    (hsq : a.p s / P = q) (htq : a.p t / P = q) :
    task c a s = z ↔ task c a t = z := by
  induction t, st using Nat.le_induction with
  | base => rfl
  | succ t st ih =>
    have le := Nat.div_le_div_right (c := P) (r.1.mono st (show t ≤ T by omega))
    have ge := Nat.div_le_div_right (c := P) (r.1.inc (show t < T by omega)).1
    have mid : a.p t / P = q := le_antisymm (ge.trans htq.le) (hsq.ge.trans le)
    apply (ih (by omega) mid).trans
    apply Classical.byContradiction
    intro ne
    exact no (mem_image.mpr ⟨t,atFlip (by omega) ne,htq⟩)

theorem fillRow (r : Full M x T a) {q : ℕ} (no : q ∉ borders P T a c z)
    (hit : q ∈ rows P (part T N c a z)) (j : Fin N) (hj : j.val / P = q) :
    j ∈ part T N c a z := by
  obtain ⟨i,hi,eq⟩ := mem_image.mp hit
  obtain ⟨s,hs,ts,hz⟩ := inPart.mp hi
  obtain ⟨t,ht,tt⟩ := r.taken j
  have hsq : a.p s / P = q := by rw [ts.1,eq]
  have htq : a.p t / P = q := by rw [tt.1,hj]
  refine inPart.mpr ⟨t,ht,tt,?_⟩
  rcases le_total s t with st|st
  · exact (constantRow r no st ht hsq htq).mp hz
  · exact (constantRow r no st hs htq hsq).mpr hz

theorem rowBound (r : Full M x T a) (hp : 0 < P) (c : Paint Z) (z : Z) :
    (rows P (part T N c a z)).card * P ≤
      (part T N c a z).card + ((flips T (task c a) z).card + 1)*P := by
  let J := part T N c a z
  let R := rows P J
  let E := insert (N/P) (borders P T a c z)
  let U := R \ E
  have bound (q : ↥U) : q.val < N/P := by
    obtain ⟨hq,h⟩ := mem_sdiff.mp q.property
    obtain ⟨i,_,e⟩ := mem_image.mp hq
    have le : q.val ≤ N/P := e ▸ Nat.div_le_div_right i.isLt.le
    exact lt_of_le_of_ne le (fun eq => h (mem_insert.mpr (Or.inl eq)))
  have valid (v : ↥U × Fin P) : v.2.val + P*v.1.val < N := by
    have le := Nat.mul_le_mul_left P (show v.1.val+1 ≤ N/P from bound _)
    rw [Nat.mul_add,mul_one] at le
    have e := Nat.div_mul_le_self N P
    rw [Nat.mul_comm] at e
    omega
  let f := fun v : ↥U × Fin P => (⟨v.2.val + P*v.1.val,valid v⟩ : Fin N)
  have div (v : ↥U × Fin P) : (f v).val/P = v.1.val := by
    simp only [f,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt v.2.isLt,zero_add]
  have mem (v : ↥U × Fin P) : f v ∈ J := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp v.1.property
    exact fillRow r (fun e => h₂ (mem_insert_of_mem e)) h₁ _ (div v)
  let g : ↥U × Fin P → ↥J := fun v => ⟨f v,mem v⟩
  have inj : Function.Injective g := by
    intro v w e
    have ef : f v = f w := congrArg Subtype.val e
    have e₁ : v.1.val = w.1.val := (div v).symm.trans (by rw [ef,div])
    have e₂ := congrArg Fin.val ef
    simp only [f,e₁] at e₂
    exact Prod.ext (Subtype.ext e₁) (Fin.ext (Nat.add_right_cancel e₂))
  have area : U.card*P ≤ J.card := by simpa [Fintype.card_coe] using Fintype.card_le_of_injective g inj
  have exc : E.card ≤ (flips T (task c a) z).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  have split : R.card ≤ U.card + E.card := by
    have le : R ⊆ U ∪ E := by
      intro y hy
      by_cases e : y ∈ E
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,e⟩)
    exact (card_le_card le).trans (card_union_le _ _)
  apply le_trans (Nat.mul_le_mul_right P split)
  rw [add_mul]
  exact Nat.add_le_add area (Nat.mul_le_mul_right _ exc)

theorem cheapRows (r : Full M x T a) (o : Fin b) (z : Color T N)
    (hp : 0 < P) (pn : P ≤ n) (kb : 0 < k) (cap : 2*k ≤ K*P)
    (cheap : cost (3*n) k o a z < (part T N (paint T N k o a) a z).card) :
    (rows P (part T N (paint T N k o a) a z)).card ≤ K := by
  apply Nat.le_of_mul_le_mul_right _ hp
  apply (rowBound r hp _ _).trans
  have l := narrow o kb r.1 z
  let u := (ports k o a z).card
  have v : (u+1)*P ≤ k := by
    have e := Nat.mul_le_mul_left (u+1) pn
    change 3*(3*n)+5*(3*n)*u+(3*n+b)*(marks N k o a z).card < _ at cheap
    linarith only [cheap,l,e,Nat.zero_le (n*u),Nat.zero_le n,
      Nat.zero_le ((3*n+b)*(marks N k o a z).card)]
  exact (Nat.add_le_add l v).trans (by omega)
end
end Adaptive
