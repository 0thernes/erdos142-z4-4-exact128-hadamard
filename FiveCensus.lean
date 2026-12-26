import Std

/-!
Integer consequences of the dimension-five incidence argument.
The geometric reduction, the two finite searches, and applicability to any
actual set are separate obligations described in the paper.
-/

namespace Z4Cap128.Five

/-- Each entry records cardinality and number of missing nonzero differences. -/
inductive Row where
  | normal (q b : Nat) (hq : q ≤ 16) (hb : b ≤ 16)
  | large (q : Nat) (hq : q ≤ 32)
  | dense (q b : Nat) (hq : q ≤ 10) (hb : b ≤ 10)
  | small (q b : Nat) (hq : q ≤ 8) (hb : b + q ≤ 32)

def Row.size : Row → Nat
  | .normal q .. | .large q .. | .dense q .. | .small q .. => q

def Row.missing : Row → Nat
  | .normal _ b .. | .dense _ b .. | .small _ b .. => b
  | .large .. => 0

def Row.norm : Row → Nat
  | .normal .. => 1
  | _ => 0

def Row.exc : Row → Nat
  | .large .. => 1
  | _ => 0

def Row.tiny : Row → Nat
  | .small .. => 1
  | _ => 0

def total (f : Row → Nat) (rows : List Row) := (rows.map f).sum

/-- Two linear inequalities, retaining the integer count of small rows. -/
theorem budget (xs : List Row) :
    total Row.size xs + 2 * total Row.tiny xs ≤
      10 * xs.length + 6 * total Row.norm xs + 22 * total Row.exc xs ∧
    total Row.size xs + total Row.missing xs ≤
      20 * xs.length + 12 * total Row.norm xs + 12 * total Row.exc xs +
        12 * total Row.tiny xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    cases x <;> simp [total, Row.size, Row.missing, Row.tiny, Row.norm, Row.exc] at * <;> omega

/-- If all intersections are in [4,9], vanishing of the sum of
(k-4)(9-k) forces each term to be zero. Thus all k are 4 modulo 5. -/
private theorem slack (ks : List Nat) (bounds : ∀ k ∈ ks, 4 ≤ k ∧ k ≤ 9) :
    (ks.map (fun k => k*k)).sum + 36 * ks.length ≤ 13 * ks.sum ∧
    ((ks.map (fun k => k*k)).sum + 36 * ks.length = 13 * ks.sum →
        ks.sum % 5 = (4 * ks.length) % 5) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have h := bounds k (by simp)
    have hh := ih (fun j hj => bounds j (by simp [hj]))
    have opts : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rcases opts with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Among 31 nonzero indices, at most 21 can be normal when the
stated hyperplane incidences and lower intersection bound hold. -/
theorem moment (h : Nat) (ks : List Nat) (count : ks.length = 31)
    (bounds : ∀ k ∈ ks, 4 ≤ k ∧ k + h ≤ 31)
    (first : ks.sum + 15*h = 15*31)
    (second : (ks.map (fun k => k*k)).sum =
        ks.sum + 7 * (31-h) * (30-h)) : h ≤ 21 := by
  have lb : ∀ ys : List Nat, (∀ k ∈ ys, 4 ≤ k) → 4 * ys.length ≤ ys.sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons k ys ih =>
      intro hk
      have h1 := hk k (by simp)
      have h2 := ih (fun j hj => hk j (by simp [hj]))
      simp only [List.length_cons, List.sum_cons]
      omega
  have l := lb ks (fun k hk => (bounds k hk).1)
  by_cases he : h = 22
  · subst h
    have a := slack ks (fun k hk => by have b := bounds k hk; omega)
    omega
  · omega

/-- Integer relaxation of the ordinary and exceptional cases. -/
theorem profile_bound (xs : List Row) (n : xs.length = 32)
    (cover : 496 ≤ total Row.missing xs)
    (cases' : (total Row.exc xs = 0 ∧ total Row.norm xs ≤ 24) ∨
              (total Row.exc xs = 1 ∧ total Row.norm xs ≤ 21)) :
    total Row.size xs ≤ 458 := by
  have b := budget xs
  rcases cases' with a | a <;> omega

/-- This profile witnesses sharpness of the numerical relaxation alone.
It has no assigned fibers or compatibility data. -/
def relaxed : List Row :=
  List.replicate 24 (.normal 16 16 (by decide) (by decide)) ++
  List.replicate 5 (.dense 10 10 (by decide) (by decide)) ++
  List.replicate 3 (.small 8 24 (by decide) (by decide))

theorem profile_attained :
    relaxed.length = 32 ∧ total Row.exc relaxed = 0 ∧ total Row.norm relaxed = 24 ∧
    total Row.missing relaxed = 506 ∧ total Row.size relaxed = 458 := by decide

#print axioms budget
#print axioms moment
#print axioms profile_bound
#print axioms profile_attained
end Z4Cap128.Five
