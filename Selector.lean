import Packed

namespace Adaptive
open Finset
open scoped Classical
noncomputable section
variable {n p g r m : ℕ} {s : Store (2^n)} {F : Type} [Field F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {gen : F}

def sel (n p j : ℕ) : Wire (2^n) := fun i =>
  if ∀ l < p, i.val.testBit l = j.testBit l then 1 else 0

theorem selector (h : init (ordinary n) ⊆ s) (hp : p ≤ n) (j : ℕ) :
    ∃ u, Build s (2*p) u ∧ sel n p j ∈ u := by
  induction p with
  | zero =>
    have e : sel n 0 j = 1 := by funext i; simp [sel]
    rw [e,mul_zero]
    exact ⟨s,.zero,h (by simp [init])⟩
  | succ p ih =>
    obtain ⟨t,b,q⟩ := ih (by omega)
    let raw : Wire (2^n) := fun i => bit (i.val.testBit p)
    have hi : raw ∈ t := b.sub (h (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
      ⟨⟨p,hp⟩,mem_univ _,rfl⟩))))
    let w : Wire (2^n) := if j.testBit p then raw else 1-raw
    have next : ∃ u, Build t 1 u ∧ w ∈ u := by
      unfold w
      split
      · exact ⟨t,Build.zero.pad (by decide),hi⟩
      · exact ⟨_,addGate 2 hi hi,mem_insert_self (gate 2 raw raw) _⟩
    obtain ⟨u,c,e⟩ := next
    obtain ⟨v,d,z⟩ := timesGate (c.sub q) e
    have eq : sel n (p+1) j = sel n p j * w := by
      funext i
      have iff : (∀ l < p+1, i.val.testBit l = j.testBit l) ↔
          (∀ l < p, i.val.testBit l = j.testBit l) ∧ i.val.testBit p = j.testBit p := by
        constructor
        · exact fun f => ⟨fun l hl => f l (by omega),f p (by omega)⟩
        · intro f l hl
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with rfl|ht
          · exact f.2
          exact f.1 l ht
      simp only [sel,iff,Pi.mul_apply,w,raw]
      cases j.testBit p <;> cases a : i.val.testBit p <;> simp [bit,a]
    rw [eq,show 2*(p+1) = 2*p+1+1 by omega]
    exact ⟨v,(b.thenDo c).thenDo d,z⟩

theorem sel_iff {j : ℕ} (hj : j < 2^p) (i : ℕ) :
    (∀ l < p, i.testBit l = j.testBit l) ↔ i % 2^p = j := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro l
    rw [Nat.testBit_mod_two_pow]
    by_cases hl : l < p
    · simp [hl,h l hl]
    · simp [hl,Nat.testBit_lt_two_pow (hj.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hl)))]
  · rintro rfl l hl
    simp [Nat.testBit_mod_two_pow,hl]

theorem multiplex {x : Fin (2^n) → F} (h : init (ordinary n) ⊆ s) (hp : 2^p ≤ n)
    (hx : Has B s x) : ∃ t, Build s (7*n^2) t ∧ (fun i => B.coord (lane hp i) (x i)) ∈ t := by
  let f := fun j : Fin n => fun i : Fin (2^n) => if lane hp i = j then B.coord j (x i) else 0
  have pn := (Nat.lt_two_pow_self (n := p)).le.trans hp
  have hz : (0 : Wire (2^n)) ∈ s := h (by simp [init])
  have one (j : Fin n) (_ : j ∈ univ) (t : Store (2^n)) (sub : s ⊆ t) :
      ∃ u, Build t (2*p+1) u ∧ f j ∈ u := by
    by_cases hj : j.val < 2^p
    · obtain ⟨u,b,d⟩ := selector (h.trans sub) pn j.val
      obtain ⟨v,c,e⟩ := timesGate d (b.sub (sub (hx j)))
      have eq : f j = sel n p j.val * coordWire B x j := by
        funext i
        simp only [f,sel,sel_iff hj,Fin.ext_iff,lane,Pi.mul_apply,coordWire]
        split <;> simp
      rw [eq]
      exact ⟨v,b.thenDo c,e⟩
    · have eq : f j = 0 := by
        funext i
        have hne : lane hp i ≠ j := fun he => hj (he ▸
          (show (lane hp i).val < 2^p from Nat.mod_lt _ (by positivity)))
        simp [f,hne]
      rw [eq]
      exact ⟨t,Build.zero.pad (Nat.zero_le _),sub hz⟩
  obtain ⟨t,b,q⟩ := batch univ f (fun _ => 2*p+1) one
  obtain ⟨u,c,w⟩ := wireSum univ f (b.sub hz) q
  have eq : ∑ j, f j = fun i => B.coord (lane hp i) (x i) := by
    funext i
    simp [f,Finset.sum_apply]
  rw [eq] at w
  refine ⟨u,(b.thenDo c).pad ?_,w⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  linarith only [Nat.mul_le_mul_left n pn,Nat.le_self_pow (by decide : 2 ≠ 0) n]

theorem smallRows (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (hp : 2^p ≤ n) (gn : g ≤ n) (gr : 2^g ≤ r) (sz : 64*n^2*r ≤ m)
    (a : Fin (g*r) → F) : rowTable B hp a ∈ yes (ordinary n) m := by
  obtain ⟨t,b,x⟩ := packed hg (by simp [init]) (by simp [init]) (rowWires B p) gn gr a
  obtain ⟨u,c,h⟩ := multiplex b.sub hp x
  have bound : 38*n^2*r + 7*n^2 ≤ m := by
    have hr : 0 < r := lt_of_lt_of_le (by positivity) gr
    linarith only [sz,Nat.le_mul_of_pos_right (n^2) hr,Nat.zero_le (n^2)]
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨u,reachable.mpr ((b.thenDo c).pad bound),h⟩,rfl⟩
end
end Adaptive
