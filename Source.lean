import Arithmetic
namespace Adaptive
open Finset Polynomial
open scoped Classical
noncomputable section
variable {N n k m : ℕ} {F : Type} [Field F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {gen : F}

def points (B : Basis (Fin n) Bit F) (A : Address N n) : Fin N → F :=
  fun i => B.equivFun.symm (A i)

theorem hasPoints (B : Basis (Fin n) Bit F) (A : Address N n) :
    Has B (init A) (points B A) := by
  intro j
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨j,mem_univ _,?_⟩
  funext i
  exact (congrFun (B.equivFun.apply_symm_apply (A i)) j).symm

def table (B : Basis (Fin n) Bit F) (A : Address N n) (h : Fin n)
    (a : Fin k → F) : Word N :=
  fun i => readBit (B.coord h (evaluate a (points B A) i))

theorem smallTable (A : Address N n) (h : Fin n) (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (size : k*(13*n^2+4*n) ≤ m) (a : Fin k → F) :
    table B A h a ∈ yes A m := by
  obtain ⟨t,b,e⟩ := horner hg (by simp [init]) (by simp [init]) (hasPoints B A) a
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨t,reachable.mpr (b.pad size),e h⟩,rfl⟩

theorem interpolateBits (B : Basis (Fin n) Bit F) (A : Address N n) (h : Fin n)
    {J : Finset (Fin N)} (hj : J.card ≤ k) (v : ↥J → Bit) :
    ∃ a : Fin k → F, ∀ i : ↥J, B.coord h (evaluate a (points B A) i.val) = v i := by
  let val := fun i : ↥J => v i • B h
  let p := fun i : ↥J => points B A i.val
  have ip : Function.Injective p :=
    fun _ _ e => Subtype.ext (A.injective (B.equivFun.symm.injective e))
  let q := Lagrange.interpolate univ p val
  have deg : q ∈ degreeLT F k := by
    apply mem_degreeLT.mpr
    apply lt_of_lt_of_le (Lagrange.degree_interpolate_lt val (ip.injOn (s := ↑(univ : Finset ↥J))))
    have e : (univ : Finset ↥J).card ≤ k := by simpa using hj
    exact_mod_cast e
  refine ⟨degreeLTEquiv F k ⟨q,deg⟩,?_⟩
  intro i
  have eq : q.eval (p i) = val i := Lagrange.eval_interpolate_at_node val ip.injOn (mem_univ i)
  change B.coord h (∑ j, degreeLTEquiv F k ⟨q,deg⟩ j * p i ^ j.val) = _
  rw [← eval_eq_sum_degreeLTEquiv deg,eq]
  unfold val
  rw [map_smul,Basis.coord_apply,Basis.repr_self]
  simp

omit [Algebra Bit F] in
theorem evalPlus (a b : Fin k → F) (p : Fin N → F) (i : Fin N) :
    evaluate (a+b) p i = evaluate a p i + evaluate b p i := by
  simp only [evaluate, Pi.add_apply,add_mul,sum_add_distrib]

theorem independent [Fintype F] (B : Basis (Fin n) Bit F) (A : Address N n)
    (h : Fin n) (k : ℕ) : Spread (table (k := k) B A h) k (Fintype.card (Fin k → F)) := by
  intro J hj w
  let U := univ.filter fun a : Fin k → F => mask J (table B A h a) = w
  have base (a : ↥U) (i : ↥J) : B.coord h (evaluate a.val (points B A) i.val) = bit (w i.val) := by
    have eq := congrFun (mem_filter.mp a.property).2 i.val
    simpa only [mask,if_pos i.property,table,bit_read] using congrArg bit eq
  choose shift sh using fun v : ↥J → Bit => interpolateBits B A h hj v
  let f := fun z : ↥U × (↥J → Bit) => z.1.val + shift z.2
  have inj : Function.Injective f := by
    rintro ⟨a,v⟩ ⟨b,u⟩ e
    change a.val + shift v = b.val + shift u at e
    have vu : v = u := by
      funext i
      have eq := congrArg (fun t => B.coord h (evaluate t (points B A) i.val)) e
      simp only [evalPlus,map_add,base a i,base b i,sh v i,sh u i,add_right_inj] at eq
      exact eq
    subst u
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Bit,ZMod.card] using
    Fintype.card_le_of_injective f inj

theorem fieldBasis (n : ℕ) (hn : 0 < n) :
    ∃ B : Basis (Fin n) Bit (GaloisField 2 n), ∃ g : GaloisField 2 n,
      ∀ i, B i = g ^ (i : Fin n).val := by
  let F := GaloisField 2 n
  let pb := Field.powerBasisOfFiniteOfSeparable Bit F
  have e : pb.dim = n := pb.finrank.symm.trans (GaloisField.finrank 2 hn.ne')
  have gen (r : ℕ) (he : pb.dim = r) :
      ∃ B : Basis (Fin r) Bit F, ∃ g : F, ∀ i, B i = g ^ (i : Fin r).val := by
    subst r
    exact ⟨pb.basis,pb.gen,pb.basis_eq_pow⟩
  exact gen n e

instance binaryFieldFinite (n : ℕ) : Fintype (GaloisField 2 n) := Fintype.ofFinite _
theorem source (A : Address N n) (hn : 0 < n) (size : k*(13*n^2+4*n) ≤ m) :
    ∃ X : (Fin k → GaloisField 2 n) → Word N,
      (∀ a, X a ∈ yes A m) ∧ Spread X k ((2^n)^k) := by
  obtain ⟨B,g,hg⟩ := fieldBasis n hn
  let j : Fin n := ⟨0,hn⟩
  refine ⟨table B A j,smallTable A j hg size,?_⟩
  have hc : Fintype.card (GaloisField 2 n) = 2^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n hn.ne'
  simpa only [Fintype.card_fun,Fintype.card_fin,hc] using independent B A j k

end
end Adaptive
