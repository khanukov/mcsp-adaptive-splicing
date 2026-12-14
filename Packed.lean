import WordSource

/-! Evaluate g coefficients per Horner round. The precomputed wires are the
    binary subset sums across powers, one family per field coordinate. -/
namespace Adaptive
open Finset
open scoped Classical
noncomputable section
variable {N n g r : ℕ} {s : Store N} {F : Type} [Field F] [Algebra Bit F]
    {B : Basis (Fin n) Bit F} {gen : F} {x : Fin N → F}

theorem allPowers (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (hz : (0 : Wire N) ∈ s) (hu : (1 : Wire N) ∈ s) (hx : Has B s x) (g : ℕ) :
    ∃ t, Build s (g*(13*n^2)) t ∧ ∀ j ≤ g, Has B t (fun i => x i ^ j) := by
  induction g with
  | zero =>
    refine ⟨s,by rw [zero_mul]; exact .zero,?_⟩
    intro j hj
    simpa [show j = 0 by omega] using constHas B 1 hz hu
  | succ g ih =>
    obtain ⟨t,h,p⟩ := ih
    obtain ⟨u,b,q⟩ := fieldTimes hg (h.sub hz) (p g le_rfl) (hx.lift h.sub)
    rw [Nat.succ_mul]
    refine ⟨u,h.thenDo b,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with e|e
    · simpa only [e,pow_succ] using q
    exact (p j (by omega)).lift b.sub

def subsetWire (B : Basis (Fin n) Bit F) (x : Fin N → F)
    (p : Fin n × (Fin g → Bit)) : Wire N :=
  ∑ j : Fin g, fun i => p.2 j * B.coord p.1 (x i ^ j.val)
def Tab (B : Basis (Fin n) Bit F) (s : Store N) (x : Fin N → F) (g : ℕ) :=
  ∀ p : Fin n × (Fin g → Bit), subsetWire B x p ∈ s

theorem Tab.lift {t : Store N} (h : Tab B s x g) (sub : s ⊆ t) : Tab B t x g :=
  fun p => sub (h p)

theorem tabulate (hz : (0 : Wire N) ∈ s) (hx : ∀ j ≤ g, Has B s (fun i => x i ^ j)) :
    ∃ t, Build s (n*2^g*(4*g)) t ∧ Tab B t x g := by
  have one (p : Fin n × (Fin g → Bit)) (_ : p ∈ univ) (t : Store N) (sub : s ⊆ t) :
      ∃ u, Build t (4*g) u ∧ subsetWire B x p ∈ u := by
    have e : 4*g = 4*(univ : Finset (Fin g)).card := by simp
    rw [e]
    apply wireSum _ _ (sub hz)
    intro j _
    rcases binary (p.2 j) with e|e
    · simp only [e,zero_mul]; exact sub hz
    · simp only [e,one_mul]; exact sub (hx j.val j.isLt.le p.1)
  obtain ⟨t,h,p⟩ := batch univ _ (fun _ => 4*g) one
  refine ⟨t,?_,fun i => p i (mem_univ _)⟩
  simpa [Fintype.card_fun,Bit,ZMod.card] using h

def coeffMask (B : Basis (Fin n) Bit F) (a : Fin g → F)
    (i l : Fin n) : Fin n × (Fin g → Bit) :=
  (l,fun j => B.coord i (a j * B l))

theorem blockFormula (B : Basis (Fin n) Bit F) (x : Fin N → F) (a : Fin g → F) (i : Fin n) :
    coordWire B (evaluate a x) i = ∑ l, subsetWire B x (coeffMask B a i l) := by
  funext v
  simp only [coordWire,evaluate,map_sum,Finset.sum_apply,subsetWire,coeffMask]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun j _ => ?_
  have eq : a j * x v ^ j.val = ∑ l, B.coord l (x v ^ j.val) • (a j * B l) := by
    rw [show (∑ l, B.coord l (x v ^ j.val) • (a j * B l)) =
        a j * ∑ l, B.coord l (x v ^ j.val) • B l by
      rw [mul_sum]; exact sum_congr rfl fun l _ => (mul_smul_comm _ _ _).symm]
    simp only [Basis.coord_apply,B.sum_repr]
  rw [eq,map_sum]
  exact sum_congr rfl fun l _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem oneBlock (hz : (0 : Wire N) ∈ s) (tab : Tab B s x g) (a : Fin g → F) :
    ∃ t, Build s (4*n^2) t ∧ Has B t (evaluate a x) := by
  have one (i : Fin n) (_ : i ∈ univ) (t : Store N) (sub : s ⊆ t) :
      ∃ u, Build t (4*n) u ∧ coordWire B (evaluate a x) i ∈ u := by
    rw [blockFormula]
    simpa only [card_univ,Fintype.card_fin] using wireSum univ
      (fun l => subsetWire B x (coeffMask B a i l)) (sub hz) (fun _ _ => sub (tab _))
  obtain ⟨t,h,p⟩ := batch univ _ (fun _ => 4*n) one
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
  exact ⟨t,by convert h using 1; ring,fun i => p i (mem_univ _)⟩

omit [Algebra Bit F] in
theorem separate {d : ℕ} (a : Fin (g+d) → F) (x : Fin N → F) :
    evaluate a x = fun i => evaluate (fun j => a (Fin.castAdd d j)) x i +
      evaluate (fun j => a (Fin.natAdd g j)) x i * x i ^ g := by
  funext i
  simp only [evaluate,Fin.sum_univ_add,sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change a (Fin.natAdd g j) * x i ^ (g + j.val) = _
  rw [pow_add]; ring

theorem rounds (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (hz : (0 : Wire N) ∈ s) (tab : Tab B s x g)
    (power : Has B s (fun i => x i ^ g)) (r : ℕ) :
    ∀ a : Fin (g*r) → F, ∃ t, Build s (r*(17*n^2+4*n)) t ∧ Has B t (evaluate a x) := by
  induction r with
  | zero =>
    rw [mul_zero,zero_mul]
    intro a
    refine ⟨s,.zero,?_⟩
    intro j
    have eq : coordWire B (evaluate a x) j = 0 := by funext i; simp [coordWire,evaluate]
    rw [eq]; exact hz
  | succ r ih =>
    rw [Nat.mul_succ,add_comm (g*r) g]
    intro a
    obtain ⟨t,h,ht⟩ := ih (fun j => a (Fin.natAdd g j))
    obtain ⟨u,p,hu⟩ := fieldTimes hg (h.sub hz) ht (power.lift h.sub)
    obtain ⟨v,l,hv⟩ := oneBlock (p.sub (h.sub hz)) (tab.lift (h.sub.trans p.sub))
      (fun j => a (Fin.castAdd (g*r) j))
    obtain ⟨w,j,hw⟩ := fieldPlus hv (hu.lift l.sub)
    rw [separate]
    refine ⟨w,?_,hw⟩
    convert ((h.thenDo p).thenDo l).thenDo j using 1
    ring

theorem packed (hg : ∀ j, B j = gen ^ (j : Fin n).val)
    (hz : (0 : Wire N) ∈ s) (hu : (1 : Wire N) ∈ s) (hx : Has B s x)
    (gn : g ≤ n) (gr : 2^g ≤ r) (a : Fin (g*r) → F) :
    ∃ t, Build s (38*n^2*r) t ∧ Has B t (evaluate a x) := by
  obtain ⟨t,b,p⟩ := allPowers hg hz hu hx g
  obtain ⟨u,l,tab⟩ := tabulate (b.sub hz) p
  obtain ⟨v,j,h⟩ := rounds hg (l.sub (b.sub hz)) tab ((p g le_rfl).lift l.sub) r a
  refine ⟨v,((b.thenDo l).thenDo j).pad ?_,h⟩
  have gr' := (Nat.lt_two_pow_self (n := g)).le.trans gr
  have nn := Nat.le_self_pow (by decide : 2 ≠ 0) n
  linarith only [Nat.mul_le_mul_left (13*n^2) gr',
    Nat.mul_le_mul (Nat.mul_le_mul_left n gr) (Nat.mul_le_mul_left 4 gn),
    Nat.mul_le_mul_left r nn]
end
end Adaptive
