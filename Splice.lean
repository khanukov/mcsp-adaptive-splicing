import Std
set_option autoImplicit false
namespace Splice
variable {Q R B : Type} [DecidableEq R]
-- A visit transforms a public interface and exactly one local memory.
structure Visit (Q R B : Type) where
  r : R
  enter : Q
  leave : Q
  pre : B
  post : B

def put (s : R → B) (r : R) (b : B) : R → B :=
  fun i => if i = r then b else s i

def chain (q z : Q) : List (Visit Q R B) → Prop
  | [] => q = z
  | v :: vs => q = v.enter ∧ chain v.leave z vs

def localOK (r : R) (b : B) : List (Visit Q R B) → Prop
  | [] => True
  | v :: vs => if r = v.r then b = v.pre ∧ localOK r v.post vs
               else localOK r b vs

inductive Run (legal : Visit Q R B → Prop) (z : Q) :
    Q → (R → B) → List (Visit Q R B) → Prop where
  | done (s) : Run legal z z s []
  | step {s v vs} : legal v → s v.r = v.pre →
      Run legal z v.leave (put s v.r v.post) vs →
      Run legal z v.enter s (v :: vs)

theorem replay (legal : Visit Q R B → Prop) (z : Q)
    (vs : List (Visit Q R B)) (q : Q) (s : R → B)
    (c : chain q z vs) (l : ∀ r, localOK r (s r) vs)
    (a : ∀ v ∈ vs, legal v) : Run legal z q s vs := by
  induction vs generalizing q s with
  | nil =>
    change q = z at c
    subst q
    exact .done _
  | cons v vs ih =>
    simp only [chain] at c
    have h := l v.r
    simp only [localOK, if_pos rfl] at h
    rw [c.1]
    refine .step (a v (by simp)) h.1 (ih _ _ c.2 ?_ ?_)
    · intro r
      by_cases e : r = v.r
      · subst r
        simpa [put] using h.2
      · simpa [localOK, put, e] using l r
    · exact fun u hu => a u (by simp [hu])

-- A read either belongs to the consumed slice or is the right frontier.
theorem frontier (x y : Nat → Option Bool) (a b : Nat)
    (slice : ∀ j, a ≤ j → j < b → x j = y j)
    (edge : x b = y b) (j : Nat) (lo : a ≤ j) (hi : j ≤ b) :
    x j = y j := by
  rcases Nat.eq_or_lt_of_le hi with e | e
  · exact e ▸ edge
  · exact slice j lo e

-- Bad records have too few patterns. Each pattern has at most m seeds.
theorem badMass (seeds patterns m weight total scale : Nat)
    (cover : seeds ≤ patterns * m)
    (uniform : m * scale ≤ total)
    (small : patterns * weight ≤ scale) :
    seeds * weight ≤ total := by
  calc
    _ ≤ patterns * m * weight := Nat.mul_le_mul_right _ cover
    _ = m * (patterns * weight) := by ac_rfl
    _ ≤ m * scale := Nat.mul_le_mul_left _ small
    _ ≤ total := uniform

def prod : List Nat → Nat
  | [] => 1
  | x :: xs => x * prod xs

theorem volume (xs : List (Nat × Nat × Nat))
    (h : ∀ x ∈ xs, 2^x.1 ≤ x.2.1 * 2^x.2.2) :
    2^(xs.map Prod.fst).sum ≤ prod (xs.map (fun x => x.2.1)) *
      2^(xs.map (fun x => x.2.2)).sum := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, prod, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy])))
      (Nat.le_of_eq (by ac_rfl))
end Splice
#print axioms Splice.replay
#print axioms Splice.frontier
#print axioms Splice.badMass
#print axioms Splice.volume

namespace Splice
-- Boolean incidence matrix, with rows indexed by bad records.
variable {α β : Type}
def hits (p : α → Bool) (xs : List α) : Nat :=
  (xs.filter p).length

theorem unionHits (xs : List α) (rs : List β) (p : β → α → Bool) :
    hits (fun x => rs.any (fun r => p r x)) xs ≤
    (rs.map (fun r => hits (p r) xs)).sum := by
  induction rs with
  | nil => simp [hits]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    apply Nat.le_trans _ (Nat.add_le_add_left ih (hits (p r) xs))
    clear ih
    induction xs with
    | nil => simp [hits]
    | cons x xs ih =>
      unfold hits at *
      cases a : p r x <;> cases b : rs.any (fun u => p u x) <;>
        simp [List.filter_cons, a, b] at * <;> omega

theorem goodSeed (xs : List α) (rs : List β) (p : β → α → Bool)
    (budget : (rs.map (fun r => hits (p r) xs)).sum < xs.length) :
    ∃ x ∈ xs, ∀ r ∈ rs, p r x = false := by
  have h := Nat.lt_of_le_of_lt (unionHits xs rs p) budget
  apply Classical.byContradiction
  intro bad
  have e : xs.filter (fun x => rs.any (fun r => p r x)) = xs := by
    apply List.filter_eq_self.mpr
    intro x hx
    cases t : rs.any (fun r => p r x) with
    | true => rfl
    | false => exact False.elim (bad ⟨x, hx, by simpa using List.any_eq_false.mp t⟩)
  unfold hits at h
  rw [e] at h
  omega
end Splice
#print axioms Splice.goodSeed
