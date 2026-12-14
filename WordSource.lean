import RowTail

namespace Adaptive
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n k p : ℕ} {F : Type} [Field F] [Algebra Bit F]

def digits (n i : ℕ) : Fin n → Bit := fun j => bit (i.testBit j.val)

theorem digits_inj {i j : ℕ} (hi : i < 2^n) (hj : j < 2^n)
    (eq : digits n i = digits n j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases h : l < n
  · simpa only [digits,read_bit] using congrArg readBit (congrFun eq ⟨l,h⟩)
  · have e := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow (hi.trans_le e),Nat.testBit_lt_two_pow (hj.trans_le e)]

-- Table positions in increasing order, input wire 0 is the least significant bit.
def ordinary (n : ℕ) : Address (2^n) n :=
  Equiv.ofBijective (fun i => digits n i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j e => Fin.ext (digits_inj i.isLt j.isLt e),by simp [Bit,ZMod.card]⟩)

def rowPoint (B : Basis (Fin n) Bit F) (p : ℕ) (i : Fin (2^n)) : F :=
  B.equivFun.symm (digits n (i.val / 2^p))

def lane (h : 2^p ≤ n) (i : Fin (2^n)) : Fin n :=
  ⟨i.val % 2^p,(Nat.mod_lt _ (by positivity)).trans_le h⟩

theorem rowWires (B : Basis (Fin n) Bit F) (p : ℕ) :
    Has B (init (ordinary n)) (rowPoint B p) := by
  intro j
  have eq : coordWire B (rowPoint B p) j =
      fun i : Fin (2^n) => bit (i.val.testBit (j.val+p)) := by
    funext i
    have h := congrFun (B.equivFun.apply_symm_apply (digits n (i.val / 2^p))) j
    exact h.trans (congrArg bit (Nat.testBit_div_two_pow _ _))
  rw [eq]
  by_cases h : j.val+p < n
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
      ⟨⟨j.val+p,h⟩,mem_univ _,rfl⟩))
  · have z : (fun i : Fin (2^n) => bit (i.val.testBit (j.val+p))) = 0 := by
      funext i
      rw [Nat.testBit_lt_two_pow (i.isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))]
      rfl
    rw [z]
    exact mem_insert_self _ _

theorem lane_inj (B : Basis (Fin n) Bit F) (h : 2^p ≤ n) :
    Function.Injective (fun i => (rowPoint B p i,lane h i)) := by
  intro i j e
  have he : digits n (i.val / 2^p) = digits n (j.val / 2^p) :=
    B.equivFun.symm.injective (congrArg Prod.fst e)
  have div := digits_inj ((Nat.div_le_self _ _).trans_lt i.isLt)
    ((Nat.div_le_self _ _).trans_lt j.isLt) he
  have md : i.val % 2^p = j.val % 2^p := congrArg Fin.val (congrArg Prod.snd e)
  apply Fin.ext
  have r := Nat.mod_add_div i.val (2^p)
  rw [md,div,Nat.mod_add_div] at r
  exact r.symm

def rowTable (B : Basis (Fin n) Bit F) (h : 2^p ≤ n) (a : Fin k → F) : Word (2^n) :=
  fun i => readBit (B.coord (lane h i) (evaluate a (rowPoint B p) i))

theorem rowInterpolation (B : Basis (Fin n) Bit F) (h : 2^p ≤ n)
    (J : Finset (Fin (2^n))) (hj : (rows (2^p) J).card ≤ k) (v : ↥J → Bit) :
    ∃ a : Fin k → F, ∀ i : ↥J, B.coord (lane h i.val)
      (evaluate a (rowPoint B p) i.val) = v i := by
  let R := J.image (rowPoint B p)
  have sm : R.card ≤ k := by
    have e : R = (rows (2^p) J).image (fun r => B.equivFun.symm (digits n r)) :=
      by rw [rows,image_image]; rfl
    rw [e]
    exact card_image_le.trans hj
  let loc := fun i : ↥J => (rowPoint B p i.val,lane h i.val)
  have inj : Function.Injective loc := fun _ _ e => Subtype.ext (lane_inj B h e)
  let bits := Function.extend loc v (fun _ => (0 : Bit))
  let values := fun r : F => B.equivFun.symm fun j => bits (r,j)
  let q := Lagrange.interpolate R id values
  have deg : q ∈ degreeLT F k := by
    apply mem_degreeLT.mpr
    apply lt_of_lt_of_le (Lagrange.degree_interpolate_lt values
      (show Set.InjOn (id : F → F) (↑R) from fun _ _ _ _ e => e))
    exact_mod_cast sm
  refine ⟨degreeLTEquiv F k ⟨q,deg⟩,?_⟩
  intro i
  have hi : rowPoint B p i.val ∈ R := mem_image_of_mem _ i.property
  have eq : q.eval (rowPoint B p i.val) = values (rowPoint B p i.val) :=
    Lagrange.eval_interpolate_at_node values Function.injective_id.injOn hi
  unfold evaluate
  rw [← eval_eq_sum_degreeLTEquiv deg,eq]
  have e := congrFun (B.equivFun.apply_symm_apply
    (fun j => bits (rowPoint B p i.val,j))) (lane h i.val)
  exact e.trans (inj.extend_apply v _ i)

theorem rowIndependent [Fintype F] (B : Basis (Fin n) Bit F) (h : 2^p ≤ n) (k : ℕ) :
    rowSpread (rowTable (k := k) B h) (2^p) k (Fintype.card (Fin k → F)) := by
  intro J hj w
  let U := univ.filter fun a : Fin k → F => mask J (rowTable B h a) = w
  have base (a : ↥U) (i : ↥J) :
      B.coord (lane h i.val) (evaluate a.val (rowPoint B p) i.val) = bit (w i.val) := by
    have eq := congrFun (mem_filter.mp a.property).2 i.val
    simpa only [mask,if_pos i.property,rowTable,bit_read] using congrArg bit eq
  choose shift sh using fun v : ↥J → Bit => rowInterpolation B h J hj v
  let f := fun z : ↥U × (↥J → Bit) => z.1.val + shift z.2
  have inj : Function.Injective f := by
    rintro ⟨a,v⟩ ⟨b,u⟩ e
    change a.val + shift v = b.val + shift u at e
    have vu : v = u := by
      funext i
      have eq := congrArg (fun t => B.coord (lane h i.val)
        (evaluate t (rowPoint B p) i.val)) e
      simp only [evalPlus,map_add,base a i,base b i,sh v i,sh u i,add_right_inj] at eq
      exact eq
    subst u
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Bit,ZMod.card] using
    Fintype.card_le_of_injective f inj
end
end Adaptive
