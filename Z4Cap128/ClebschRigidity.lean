/-
  Z4Cap128.ClebschRigidity
  Exact F_2^4 Difference-Avoidance Rigidity via Triangles & the Clebsch Graph:
    1. Any A subset F_2^4 avoiding a nonzero diff d has |A| <= 8 (involution pairing).
    2. Any A subset F_2^4 avoiding a triangle {d1, d2, d1^d2} has |A| <= 4.
    3. Any A subset F_2^4 avoiding the Clebsch generators {1, 2, 4, 8, 15} has |A| <= 5.
    4. Exact Rigidity Theorem: any A subset F_2^4 with |A| >= 6 avoiding a difference set B
       is dominated by a half-cube normal v != 0 satisfying <v, d> = 1 for all d in B.
  Zero Mathlib, zero Classical.choice.
-/
import Z4Cap128.Witness128

namespace Z4Cap128

/-- Safe XOR on Fin 16. -/
def xor16 (a b : Fin 16) : Fin 16 :=
  ⟨a.val ^^^ b.val, by
    have h : ∀ x y : Fin 16, x.val ^^^ y.val < 16 := by decide
    exact h a b⟩

theorem xor16_comm (a b : Fin 16) : xor16 a b = xor16 b a := by
  have h : ∀ x y : Fin 16, xor16 x y = xor16 y x := by decide
  exact h a b

theorem xor16_assoc (a b c : Fin 16) : xor16 (xor16 a b) c = xor16 a (xor16 b c) := by
  have h : ∀ x y z : Fin 16, xor16 (xor16 x y) z = xor16 x (xor16 y z) := by decide
  exact h a b c

theorem xor16_self (a : Fin 16) : xor16 a a = 0 := by
  have h : ∀ x : Fin 16, xor16 x x = 0 := by decide
  exact h a

theorem xor16_zero_right (a : Fin 16) : xor16 a 0 = a := by
  have h : ∀ x : Fin 16, xor16 x 0 = x := by decide
  exact h a

theorem xor16_zero_left (a : Fin 16) : xor16 0 a = a := by
  rw [xor16_comm, xor16_zero_right]

/-- Sum of f over a list of Fin 16 via structural foldl. -/
def sumList16 (l : List (Fin 16)) (f : Fin 16 → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

/-- Sum of f over Fin 16. -/
def sum16 (f : Fin 16 → Nat) : Nat :=
  sumList16 (List.finRange 16) f

/-- Cardinality of a Boolean subset of Fin 16. -/
def card16 (A : Fin 16 → Bool) : Nat :=
  sum16 (fun x => if A x then 1 else 0)

theorem foldl_add_init {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem sumList16_cons (a : Fin 16) (t : List (Fin 16)) (f : Fin 16 → Nat) :
    sumList16 (a :: t) f = f a + sumList16 t f := by
  simp only [sumList16, List.foldl_cons, Nat.zero_add]
  exact foldl_add_init t f (f a)

theorem sumList16_add (l : List (Fin 16)) (f g : Fin 16 → Nat) :
    sumList16 l (fun x => f x + g x) = sumList16 l f + sumList16 l g := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [sumList16_cons, sumList16_cons, sumList16_cons, ih]; omega

theorem sum16_add (f g : Fin 16 → Nat) :
    sum16 (fun x => f x + g x) = sum16 f + sum16 g :=
  sumList16_add (List.finRange 16) f g

theorem sumList16_le (l : List (Fin 16)) (f g : Fin 16 → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumList16 l f ≤ sumList16 l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    rw [sumList16_cons, sumList16_cons]
    have ha := h a (List.Mem.head t)
    have ht := ih (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem sum16_le (f g : Fin 16 → Nat) (h : ∀ x : Fin 16, f x ≤ g x) :
    sum16 f ≤ sum16 g :=
  sumList16_le (List.finRange 16) f g (fun x _ => h x)

theorem sumList16_const (l : List (Fin 16)) (c : Nat) : sumList16 l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList16]
  | cons a t ih =>
    rw [sumList16_cons, ih, List.length_cons, Nat.succ_mul]
    omega

theorem sum16_const (c : Nat) : sum16 (fun _ => c) = 16 * c := by
  rw [sum16, sumList16_const, List.length_finRange]

theorem sumList16_zero (l : List (Fin 16)) (f : Fin 16 → Nat) (h : ∀ x ∈ l, f x = 0) :
    sumList16 l f = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumList16_cons, h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx))]

theorem sumList16_point (l : List (Fin 16)) (hnd : l.Nodup) (x0 : Fin 16) (hmem : x0 ∈ l) (g : Fin 16 → Nat) :
    sumList16 l (fun x => if x = x0 then g x else 0) = g x0 := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    rw [sumList16_cons]
    have hnd' := List.nodup_cons.mp hnd
    cases hmem with
    | head =>
      simp only [↓reduceIte]
      have hz : sumList16 t (fun x => if x = x0 then g x else 0) = 0 :=
        sumList16_zero t _ (fun x hx => by
          have hne : x ≠ x0 := fun heq => hnd'.1 (heq ▸ hx)
          simp [hne])
      omega
    | tail _ htl =>
      have hne : a ≠ x0 := fun heq => hnd'.1 (heq ▸ htl)
      simp only [hne, ↓reduceIte, Nat.zero_add]
      exact ih hnd'.2 htl

theorem sum16_point (x0 : Fin 16) (g : Fin 16 → Nat) :
    sum16 (fun x => if x = x0 then g x else 0) = g x0 :=
  sumList16_point (List.finRange 16) (List.nodup_finRange 16) x0 (List.mem_finRange x0) g

theorem sumList16_swap (l1 l2 : List (Fin 16)) (H : Fin 16 → Fin 16 → Nat) :
    sumList16 l1 (fun x => sumList16 l2 (fun y => H x y)) =
    sumList16 l2 (fun y => sumList16 l1 (fun x => H x y)) := by
  induction l1 with
  | nil =>
    simp only [sumList16, List.foldl_nil]
    exact (sumList16_zero l2 (fun _ => 0) (fun _ _ => rfl)).symm
  | cons a t ih =>
    rw [sumList16_cons, ih]
    have hstep : (fun y => sumList16 (a :: t) (fun x => H x y)) =
                 (fun y => H a y + sumList16 t (fun x => H x y)) := by
      funext y; exact sumList16_cons a t (fun x => H x y)
    rw [hstep, sumList16_add]

theorem sum16_swap (H : Fin 16 → Fin 16 → Nat) :
    sum16 (fun x => sum16 (fun y => H x y)) = sum16 (fun y => sum16 (fun x => H x y)) :=
  sumList16_swap (List.finRange 16) (List.finRange 16) H

/-- Sum16 invariance under ANY bijection on Fin 16 (zero tactic bloat, instant!). -/
theorem sum16_bijection (T Tinv : Fin 16 → Fin 16)
    (hL : ∀ x : Fin 16, Tinv (T x) = x) (hR : ∀ y : Fin 16, T (Tinv y) = y)
    (f : Fin 16 → Nat) :
    sum16 (fun x => f (T x)) = sum16 f := by
  have hTpoint : ∀ y : Fin 16,
      sum16 (fun x => if T x = y then f (T x) else 0) = f y := by
    intro y
    have hfun : (fun x : Fin 16 => if T x = y then f (T x) else 0) =
                (fun x : Fin 16 => if x = Tinv y then f y else 0) := by
      funext x
      by_cases hx : x = Tinv y
      · subst hx; rw [hR y]; simp
      · have hne : T x ≠ y := fun h => hx (by rw [← hL x, h])
        simp [hx, hne]
    rw [hfun, sum16_point (Tinv y) (fun _ => f y)]
  have hdecomp : ∀ x : Fin 16,
      f (T x) = sum16 (fun y => if T x = y then f (T x) else 0) := by
    intro x
    have hfun : (fun y : Fin 16 => if T x = y then f (T x) else 0) =
                (fun y : Fin 16 => if y = T x then f (T x) else 0) := by
      funext y
      by_cases h : T x = y
      · subst h; simp
      · have h' : y ≠ T x := Ne.symm h
        simp [h, h']
    rw [hfun, sum16_point (T x) (fun _ => f (T x))]
  calc sum16 (fun x => f (T x))
      = sum16 (fun x => sum16 (fun y => if T x = y then f (T x) else 0)) := by
          congr 1; funext x; exact hdecomp x
    _ = sum16 (fun y => sum16 (fun x => if T x = y then f (T x) else 0)) := sum16_swap _
    _ = sum16 f := by congr 1; funext y; exact hTpoint y

/-- Avoidance predicate on Fin 16. -/
def Avoids16 (A : Fin 16 → Bool) (d : Fin 16) : Prop :=
  ∀ q : Fin 16, ¬ (A q = true ∧ A (xor16 q d) = true)

/-- LEMMA 1 (Involution Pairing): If A avoids ANY nonzero difference d, then card16 A <= 8! -/
theorem avoids_nonzero_card_le_8 (A : Fin 16 → Bool) (d : Fin 16) (_hd : d ≠ 0)
    (hav : Avoids16 A d) : card16 A ≤ 8 := by
  have hshift : card16 (fun q => A (xor16 q d)) = card16 A :=
    sum16_bijection (fun q => xor16 q d) (fun q => xor16 q d)
      (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
      (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
      (fun q => if A q then 1 else 0)
  have hsum : card16 A + card16 A =
      sum16 (fun q => (if A q then 1 else 0) + (if A (xor16 q d) then 1 else 0)) := by
    rw [sum16_add]; exact congrArg (card16 A + ·) hshift.symm
  have hle : sum16 (fun q => (if A q then 1 else 0) + (if A (xor16 q d) then 1 else 0)) ≤ 16 := by
    have hpt : ∀ q : Fin 16, (if A q then 1 else 0) + (if A (xor16 q d) then 1 else 0) ≤ 1 := by
      intro q
      cases h1 : A q <;> cases h2 : A (xor16 q d)
      · decide
      · decide
      · decide
      · exact absurd ⟨h1, h2⟩ (hav q)
    have h1 := sum16_le _ (fun _ => 1) hpt
    rw [sum16_const] at h1
    omega
  omega

/-- LEMMA 2 (Triangle Bound): If A avoids d1, d2, and d1^d2, then card16 A <= 4! -/
theorem avoids_triangle_card_le_4 (A : Fin 16 → Bool) (d1 d2 : Fin 16)
    (hav1 : Avoids16 A d1) (hav2 : Avoids16 A d2) (hav3 : Avoids16 A (xor16 d1 d2)) :
    card16 A ≤ 4 := by
  have hshift : ∀ d : Fin 16, card16 (fun q => A (xor16 q d)) = card16 A := fun d =>
    sum16_bijection (fun q => xor16 q d) (fun q => xor16 q d)
      (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
      (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
      (fun q => if A q then 1 else 0)
  have h4 : 4 * card16 A =
      sum16 (fun q => (if A q then 1 else 0) +
                      (if A (xor16 q d1) then 1 else 0) +
                      (if A (xor16 q d2) then 1 else 0) +
                      (if A (xor16 q (xor16 d1 d2)) then 1 else 0)) := by
    rw [sum16_add, sum16_add, sum16_add]
    change 4 * card16 A = card16 A + card16 (fun q => A (xor16 q d1)) +
                          card16 (fun q => A (xor16 q d2)) +
                          card16 (fun q => A (xor16 q (xor16 d1 d2)))
    rw [hshift d1, hshift d2, hshift (xor16 d1 d2)]
    omega
  have hle : sum16 (fun q => (if A q then 1 else 0) +
                      (if A (xor16 q d1) then 1 else 0) +
                      (if A (xor16 q d2) then 1 else 0) +
                      (if A (xor16 q (xor16 d1 d2)) then 1 else 0)) ≤ 16 := by
    have hpt : ∀ q : Fin 16,
        (if A q then 1 else 0) + (if A (xor16 q d1) then 1 else 0) +
        (if A (xor16 q d2) then 1 else 0) + (if A (xor16 q (xor16 d1 d2)) then 1 else 0) ≤ 1 := by
      intro q
      cases h0 : A q <;> cases h1 : A (xor16 q d1) <;>
      cases h2 : A (xor16 q d2) <;> cases h3 : A (xor16 q (xor16 d1 d2))
      · decide
      · decide
      · decide
      · exfalso; apply hav1 (xor16 q d2)
        rw [xor16_assoc, xor16_comm d2 d1]; exact ⟨h2, h3⟩
      · decide
      · exfalso; apply hav2 (xor16 q d1)
        rw [xor16_assoc]; exact ⟨h1, h3⟩
      · exfalso; apply hav3 (xor16 q d1)
        have : xor16 (xor16 q d1) (xor16 d1 d2) = xor16 q d2 := by
          rw [← xor16_assoc, xor16_assoc q d1 d1, xor16_self, xor16_zero_right]
        rw [this]; exact ⟨h1, h2⟩
      · exfalso; apply hav2 (xor16 q d1)
        rw [xor16_assoc]; exact ⟨h1, h3⟩
      · decide
      · exfalso; exact hav3 q ⟨h0, h3⟩
      · exfalso; exact hav2 q ⟨h0, h2⟩
      · exfalso; exact hav2 q ⟨h0, h2⟩
      · exfalso; exact hav1 q ⟨h0, h1⟩
      · exfalso; exact hav1 q ⟨h0, h1⟩
      · exfalso; exact hav1 q ⟨h0, h1⟩
      · exfalso; exact hav1 q ⟨h0, h1⟩
    have hbound := sum16_le _ (fun _ => 1) hpt
    rw [sum16_const] at hbound
    omega
  omega

/-- Explicit expansion of card16 into its 16 terms. -/
private theorem card16_expand (A : Fin 16 → Bool) :
    card16 A =
      (if A ⟨0, by decide⟩ then 1 else 0) + (if A ⟨1, by decide⟩ then 1 else 0) +
      (if A ⟨2, by decide⟩ then 1 else 0) + (if A ⟨3, by decide⟩ then 1 else 0) +
      (if A ⟨4, by decide⟩ then 1 else 0) + (if A ⟨5, by decide⟩ then 1 else 0) +
      (if A ⟨6, by decide⟩ then 1 else 0) + (if A ⟨7, by decide⟩ then 1 else 0) +
      (if A ⟨8, by decide⟩ then 1 else 0) + (if A ⟨9, by decide⟩ then 1 else 0) +
      (if A ⟨10, by decide⟩ then 1 else 0) + (if A ⟨11, by decide⟩ then 1 else 0) +
      (if A ⟨12, by decide⟩ then 1 else 0) + (if A ⟨13, by decide⟩ then 1 else 0) +
      (if A ⟨14, by decide⟩ then 1 else 0) + (if A ⟨15, by decide⟩ then 1 else 0) := by
  have hfr : List.finRange 16 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
       ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩] := by decide
  rw [card16, sum16, sumList16, hfr]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]

/-- LEMMA 3 (Clebsch Graph Independence Bound): alpha(Clebsch) <= 5!
    Zero-search combinatorial proof: translate any x0 in A to 0, killing N(0)={1,2,4,8,15},
    then split on the 4 weight-3 vertices T={7,11,13,14} against the 3 complementary pairs
    in P={3,12},{5,10},{6,9}. Instant in the Lean kernel! -/
theorem clebsch_indep_le_5 (A : Fin 16 → Bool)
    (h1 : Avoids16 A ⟨1, by decide⟩) (h2 : Avoids16 A ⟨2, by decide⟩)
    (h4 : Avoids16 A ⟨4, by decide⟩) (h8 : Avoids16 A ⟨8, by decide⟩)
    (h15 : Avoids16 A ⟨15, by decide⟩) :
    card16 A ≤ 5 := by
  match hfind : (List.finRange 16).find? (fun x => A x) with
  | none =>
    have hall0 : ∀ x : Fin 16, A x = false := fun x => by
      cases hx : A x
      · rfl
      · have := List.find?_eq_none.mp hfind x (List.mem_finRange x)
        simp [hx] at this
    rw [card16_expand]
    simp [hall0]
  | some x0 =>
    have hAx0 : A x0 = true := List.find?_some hfind
    let A' : Fin 16 → Bool := fun x => A (xor16 x x0)
    have hcard : card16 A' = card16 A :=
      sum16_bijection (fun x => xor16 x x0) (fun x => xor16 x x0)
        (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
        (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
        (fun x => if A x then 1 else 0)
    rw [← hcard]
    have hav' : ∀ d : Fin 16, Avoids16 A d → Avoids16 A' d := fun d hd q ⟨ha, hb⟩ => by
      apply hd (xor16 q x0)
      have heq : xor16 (xor16 q x0) d = xor16 (xor16 q d) x0 := by
        rw [xor16_assoc, xor16_comm x0 d, ← xor16_assoc]
      rw [heq]; exact ⟨ha, hb⟩
    have h1' := hav' ⟨1, by decide⟩ h1
    have h2' := hav' ⟨2, by decide⟩ h2
    have h4' := hav' ⟨4, by decide⟩ h4
    have h8' := hav' ⟨8, by decide⟩ h8
    have h15' := hav' ⟨15, by decide⟩ h15
    have h0' : A' ⟨0, by decide⟩ = true := by
      change A (xor16 0 x0) = true; rw [xor16_zero_left]; exact hAx0
    have hno : ∀ (u v : Fin 16), (∃ d ∈ ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨15, by decide⟩] : List (Fin 16)), xor16 u d = v) →
        (if A' u then 1 else 0) + (if A' v then 1 else 0) ≤ 1 := by
      intro u v ⟨d, hdmem, hduv⟩
      cases hu : A' u <;> cases hv : A' v
      · decide
      · decide
      · decide
      · exfalso
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
        rcases hdmem with rfl | rfl | rfl | rfl | rfl
        · exact h1' u ⟨hu, hduv.symm ▸ hv⟩
        · exact h2' u ⟨hu, hduv.symm ▸ hv⟩
        · exact h4' u ⟨hu, hduv.symm ▸ hv⟩
        · exact h8' u ⟨hu, hduv.symm ▸ hv⟩
        · exact h15' u ⟨hu, hduv.symm ▸ hv⟩
    have e01 := hno ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨⟨1, by decide⟩, by simp, by decide⟩
    have e02 := hno ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨⟨2, by decide⟩, by simp, by decide⟩
    have e04 := hno ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨⟨4, by decide⟩, by simp, by decide⟩
    have e08 := hno ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨⟨8, by decide⟩, by simp, by decide⟩
    have e0f := hno ⟨0, by decide⟩ ⟨15, by decide⟩ ⟨⟨15, by decide⟩, by simp, by decide⟩
    have e3c := hno ⟨3, by decide⟩ ⟨12, by decide⟩ ⟨⟨15, by decide⟩, by simp, by decide⟩
    have e5a := hno ⟨5, by decide⟩ ⟨10, by decide⟩ ⟨⟨15, by decide⟩, by simp, by decide⟩
    have e69 := hno ⟨6, by decide⟩ ⟨9, by decide⟩ ⟨⟨15, by decide⟩, by simp, by decide⟩
    have e37 := hno ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨⟨4, by decide⟩, by simp, by decide⟩
    have e3b := hno ⟨3, by decide⟩ ⟨11, by decide⟩ ⟨⟨8, by decide⟩, by simp, by decide⟩
    have ecd := hno ⟨12, by decide⟩ ⟨13, by decide⟩ ⟨⟨1, by decide⟩, by simp, by decide⟩
    have ece := hno ⟨12, by decide⟩ ⟨14, by decide⟩ ⟨⟨2, by decide⟩, by simp, by decide⟩
    have e57 := hno ⟨5, by decide⟩ ⟨7, by decide⟩ ⟨⟨2, by decide⟩, by simp, by decide⟩
    have e5d := hno ⟨5, by decide⟩ ⟨13, by decide⟩ ⟨⟨8, by decide⟩, by simp, by decide⟩
    have eab := hno ⟨10, by decide⟩ ⟨11, by decide⟩ ⟨⟨1, by decide⟩, by simp, by decide⟩
    have eae := hno ⟨10, by decide⟩ ⟨14, by decide⟩ ⟨⟨4, by decide⟩, by simp, by decide⟩
    have e67 := hno ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨⟨1, by decide⟩, by simp, by decide⟩
    have e6e := hno ⟨6, by decide⟩ ⟨14, by decide⟩ ⟨⟨8, by decide⟩, by simp, by decide⟩
    have e9b := hno ⟨9, by decide⟩ ⟨11, by decide⟩ ⟨⟨2, by decide⟩, by simp, by decide⟩
    have e9d := hno ⟨9, by decide⟩ ⟨13, by decide⟩ ⟨⟨4, by decide⟩, by simp, by decide⟩
    rw [card16_expand]
    simp only [h0', ↓reduceIte] at e01 e02 e04 e08 e0f ⊢
    cases h7 : A' ⟨7, by decide⟩ <;> cases h11 : A' ⟨11, by decide⟩ <;>
    cases h13 : A' ⟨13, by decide⟩ <;> cases h14 : A' ⟨14, by decide⟩ <;>
    simp only [h7, h11, h13, h14, Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- Linear map on Fin 16 specified by images of the 4 standard basis vectors (1, 2, 4, 8). -/
def linMap16 (c0 c1 c2 c3 : Fin 16) (x : Fin 16) : Fin 16 :=
  let v0 := if (x.val &&& 1) == 1 then c0 else 0
  let v1 := if ((x.val >>> 1) &&& 1) == 1 then c1 else 0
  let v2 := if ((x.val >>> 2) &&& 1) == 1 then c2 else 0
  let v3 := if ((x.val >>> 3) &&& 1) == 1 then c3 else 0
  xor16 (xor16 v0 v1) (xor16 v2 v3)

theorem linMap16_xor (c0 c1 c2 c3 x y : Fin 16) :
    linMap16 c0 c1 c2 c3 (xor16 x y) = xor16 (linMap16 c0 c1 c2 c3 x) (linMap16 c0 c1 c2 c3 y) := by
  simp only [linMap16]
  have hb0 : ((xor16 x y).val &&& 1 == 1) = xor (x.val &&& 1 == 1) (y.val &&& 1 == 1) := by
    have : ∀ a b : Fin 16, ((xor16 a b).val &&& 1 == 1) = xor (a.val &&& 1 == 1) (b.val &&& 1 == 1) := by decide
    exact this x y
  have hb1 : (((xor16 x y).val >>> 1) &&& 1 == 1) = xor ((x.val >>> 1) &&& 1 == 1) ((y.val >>> 1) &&& 1 == 1) := by
    have : ∀ a b : Fin 16, (((xor16 a b).val >>> 1) &&& 1 == 1) = xor ((a.val >>> 1) &&& 1 == 1) ((b.val >>> 1) &&& 1 == 1) := by decide
    exact this x y
  have hb2 : (((xor16 x y).val >>> 2) &&& 1 == 1) = xor ((x.val >>> 2) &&& 1 == 1) ((y.val >>> 2) &&& 1 == 1) := by
    have : ∀ a b : Fin 16, (((xor16 a b).val >>> 2) &&& 1 == 1) = xor ((a.val >>> 2) &&& 1 == 1) ((b.val >>> 2) &&& 1 == 1) := by decide
    exact this x y
  have hb3 : (((xor16 x y).val >>> 3) &&& 1 == 1) = xor ((x.val >>> 3) &&& 1 == 1) ((y.val >>> 3) &&& 1 == 1) := by
    have : ∀ a b : Fin 16, (((xor16 a b).val >>> 3) &&& 1 == 1) = xor ((a.val >>> 3) &&& 1 == 1) ((b.val >>> 3) &&& 1 == 1) := by decide
    exact this x y
  rw [hb0, hb1, hb2, hb3]
  have hbit : ∀ (c : Fin 16) (p q : Bool),
      (if xor p q then c else 0) = xor16 (if p then c else 0) (if q then c else 0) := by
    intro c p q; cases p <;> cases q <;> simp [xor16_self, xor16_zero_right, xor16_comm]
  rw [hbit c0, hbit c1, hbit c2, hbit c3]
  have h4 : ∀ a1 b1 a2 b2 : Fin 16,
      xor16 (xor16 a1 b1) (xor16 a2 b2) = xor16 (xor16 a1 a2) (xor16 b1 b2) := by
    intro a1 b1 a2 b2
    rw [xor16_assoc, ← xor16_assoc b1 a2 b2, xor16_comm b1 a2, xor16_assoc a2 b1 b2, ← xor16_assoc]
  rw [h4 (if (x.val &&& 1 == 1) then c0 else 0),
      h4 (if ((x.val >>> 2) &&& 1 == 1) then c2 else 0),
      h4]

/-- Basis test: 4 vectors form a basis of F_2^4 iff no nonempty combination is 0. -/
def isBasis16 (e0 e1 e2 e3 : Fin 16) : Bool :=
  (List.finRange 16).all fun x => x.val == 0 || linMap16 e0 e1 e2 e3 x != 0

/-- Explicit inverse of a basis linear map on Fin 16 (by finite search). -/
def linMapInv (e0 e1 e2 e3 y : Fin 16) : Fin 16 :=
  match (List.finRange 16).find? (fun x => linMap16 e0 e1 e2 e3 x == y) with
  | some x => x
  | none => 0

theorem linMap16_inj_of_basis (e0 e1 e2 e3 : Fin 16) (hb : isBasis16 e0 e1 e2 e3 = true) :
    ∀ x y : Fin 16, linMap16 e0 e1 e2 e3 x = linMap16 e0 e1 e2 e3 y → x = y := by
  intro x y hxy
  have hzero : linMap16 e0 e1 e2 e3 (xor16 x y) = 0 := by
    rw [linMap16_xor, hxy, xor16_self]
  have hall := List.all_eq_true.mp hb (xor16 x y) (List.mem_finRange _)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hall
  rcases hall with h0 | hne
  · have hxy0 : xor16 x y = 0 := Fin.ext h0
    have : ∀ a b : Fin 16, xor16 a b = 0 → a = b := by decide
    exact this x y hxy0
  · exact absurd hzero hne

private theorem linMap16_surj_of_inj (f : Fin 16 → Fin 16) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ y : Fin 16, ∃ x : Fin 16, f x = y := by
  intro y
  let inImg (z : Fin 16) : Bool := (List.finRange 16).any (fun x => f x == z)
  have hhit : ∀ x : Fin 16, inImg (f x) = true := fun x =>
    List.any_eq_true.mpr ⟨x, List.mem_finRange x, by simp⟩
  have hcnt : ∀ z : Fin 16,
      sum16 (fun x => if f x = z then 1 else 0) ≤ (if inImg z then 1 else 0) := by
    intro z
    by_cases hz : inImg z = true
    · simp only [hz, ↓reduceIte]
      rcases List.any_eq_true.mp hz with ⟨x0, _, hx0⟩
      have hfx0 : f x0 = z := beq_iff_eq.mp hx0
      have hfun : (fun x : Fin 16 => if f x = z then 1 else 0) =
                  (fun x : Fin 16 => if x = x0 then 1 else 0) := by
        funext x
        by_cases hx : x = x0
        · subst hx; simp [hfx0]
        · have hne : f x ≠ z := fun h => hx (hinj x x0 (h.trans hfx0.symm))
          simp [hx, hne]
      rw [hfun, sum16_point x0 (fun _ => 1)]
      exact Nat.le_refl 1
    · have hzf : inImg z = false := Bool.eq_false_iff.mpr hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte]
      have hall0 : ∀ x : Fin 16, f x ≠ z := fun x h => by
        have := hhit x; rw [h, hzf] at this; contradiction
      have hfun : (fun x : Fin 16 => if f x = z then 1 else 0) = (fun _ => 0) := by
        funext x; simp [hall0 x]
      rw [hfun, sum16_const]; omega
  have htot : sum16 (fun z => sum16 (fun x => if f x = z then 1 else 0)) = 16 := by
    rw [sum16_swap]
    have hinner : (fun x : Fin 16 => sum16 (fun z => if f x = z then 1 else 0)) = (fun _ => 1) := by
      funext x
      have h1 : (fun z : Fin 16 => if f x = z then 1 else 0) =
                (fun z : Fin 16 => if z = f x then 1 else 0) := by
        funext z
        by_cases h : f x = z
        · subst h; simp
        · have h' : z ≠ f x := Ne.symm h
          simp [h, h']
      rw [h1, sum16_point (f x) (fun _ => 1)]
    rw [hinner, sum16_const]
  have hsum_img : sum16 (fun z => if inImg z then 1 else 0) ≥ 16 := by
    have hle := sum16_le _ _ hcnt; omega
  have hinImg_y : inImg y = true := by
    cases hy : inImg y
    · exfalso
      have hle : sum16 (fun z => (if inImg z then 1 else 0) + (if z = y then 1 else 0)) ≤ 16 := by
        have hpt : ∀ z : Fin 16, (if inImg z then 1 else 0) + (if z = y then 1 else 0) ≤ 1 := by
          intro z; by_cases hzy : z = y
          · subst hzy; simp [hy]
          · cases inImg z <;> simp [hzy]
        have h1 := sum16_le _ (fun _ => 1) hpt
        rw [sum16_const] at h1; omega
      rw [sum16_add, sum16_point y (fun _ => 1)] at hle
      omega
    · rfl
  rcases List.any_eq_true.mp hinImg_y with ⟨x, _, hx⟩
  exact ⟨x, beq_iff_eq.mp hx⟩

theorem linMapInv_right (e0 e1 e2 e3 : Fin 16) (hb : isBasis16 e0 e1 e2 e3 = true) (y : Fin 16) :
    linMap16 e0 e1 e2 e3 (linMapInv e0 e1 e2 e3 y) = y := by
  have hsurj := linMap16_surj_of_inj (linMap16 e0 e1 e2 e3) (linMap16_inj_of_basis e0 e1 e2 e3 hb) y
  simp only [linMapInv]
  cases hf : (List.finRange 16).find? (fun x => linMap16 e0 e1 e2 e3 x == y) with
  | some x =>
    dsimp only
    have hx := List.find?_some hf
    exact beq_iff_eq.mp hx
  | none =>
    rcases hsurj with ⟨x, hx⟩
    have hnone := List.find?_eq_none.mp hf x (List.mem_finRange x)
    simp [hx] at hnone

theorem linMapInv_left (e0 e1 e2 e3 : Fin 16) (hb : isBasis16 e0 e1 e2 e3 = true) (x : Fin 16) :
    linMapInv e0 e1 e2 e3 (linMap16 e0 e1 e2 e3 x) = x := by
  apply linMap16_inj_of_basis e0 e1 e2 e3 hb
  exact linMapInv_right e0 e1 e2 e3 hb (linMap16 e0 e1 e2 e3 x)

/-- LEMMA 3B (Arbitrary Basis Clebsch Bound): If A avoids a basis {e0, e1, e2, e3} AND e0^e1^e2^e3,
    then card16 A <= 5! -/
theorem avoids_clebsch_basis_card_le_5 (A : Fin 16 → Bool) (e0 e1 e2 e3 : Fin 16)
    (hb : isBasis16 e0 e1 e2 e3 = true)
    (h0 : Avoids16 A e0) (h1 : Avoids16 A e1) (h2 : Avoids16 A e2) (h3 : Avoids16 A e3)
    (hsum : Avoids16 A (xor16 (xor16 e0 e1) (xor16 e2 e3))) :
    card16 A ≤ 5 := by
  let T := linMap16 e0 e1 e2 e3
  let Tinv := linMapInv e0 e1 e2 e3
  let A' : Fin 16 → Bool := fun x => A (T x)
  have hcard : card16 A' = card16 A :=
    sum16_bijection T Tinv (linMapInv_left e0 e1 e2 e3 hb) (linMapInv_right e0 e1 e2 e3 hb)
      (fun x => if A x then 1 else 0)
  rw [← hcard]
  have hT1 : T ⟨1, by decide⟩ = e0 := by
    change xor16 (xor16 e0 0) (xor16 0 0) = e0; simp [xor16_zero_right]
  have hT2 : T ⟨2, by decide⟩ = e1 := by
    change xor16 (xor16 0 e1) (xor16 0 0) = e1; simp [xor16_zero_right, xor16_zero_left]
  have hT4 : T ⟨4, by decide⟩ = e2 := by
    change xor16 (xor16 0 0) (xor16 e2 0) = e2; simp [xor16_zero_right, xor16_zero_left]
  have hT8 : T ⟨8, by decide⟩ = e3 := by
    change xor16 (xor16 0 0) (xor16 0 e3) = e3; simp [xor16_zero_right, xor16_zero_left]
  have hT15 : T ⟨15, by decide⟩ = xor16 (xor16 e0 e1) (xor16 e2 e3) := rfl
  apply clebsch_indep_le_5 A'
  · intro q ⟨ha, hb'⟩; apply h0 (T q); rw [← hT1, ← linMap16_xor]; exact ⟨ha, hb'⟩
  · intro q ⟨ha, hb'⟩; apply h1 (T q); rw [← hT2, ← linMap16_xor]; exact ⟨ha, hb'⟩
  · intro q ⟨ha, hb'⟩; apply h2 (T q); rw [← hT4, ← linMap16_xor]; exact ⟨ha, hb'⟩
  · intro q ⟨ha, hb'⟩; apply h3 (T q); rw [← hT8, ← linMap16_xor]; exact ⟨ha, hb'⟩
  · intro q ⟨ha, hb'⟩; apply hsum (T q); rw [← hT15, ← linMap16_xor]; exact ⟨ha, hb'⟩

/-- Constructive F_2^4 odd-cycle vs half-cube dichotomy (zero Classical.choice, instant!). -/
private theorem f2_4_odd_cycle_or_normal (B : Fin 16 → Bool) (hB0 : B 0 = false) :
    (∃ v : Fin 16, v ≠ 0 ∧ ∀ d : Fin 16, B d = true → dot4 v.val d.val = true) ∨
    (∃ d1 d2 : Fin 16, B d1 = true ∧ B d2 = true ∧ B (xor16 d1 d2) = true) ∨
    (∃ e0 e1 e2 e3 : Fin 16, isBasis16 e0 e1 e2 e3 = true ∧
      B e0 = true ∧ B e1 = true ∧ B e2 = true ∧ B e3 = true ∧
      B (xor16 (xor16 e0 e1) (xor16 e2 e3)) = true) := by
  match h0 : (List.finRange 16).find? (fun d => B d) with
  | none =>
    left; refine ⟨⟨1, by decide⟩, by decide, fun d hd => ?_⟩
    have := List.find?_eq_none.mp h0 d (List.mem_finRange d)
    simp [hd] at this
  | some e0 =>
    have hBe0 : B e0 = true := List.find?_some h0
    have he0_ne : e0 ≠ 0 := fun h => by subst h; rw [hB0] at hBe0; contradiction
    match h1 : (List.finRange 16).find? (fun d => B d && d != e0) with
    | none =>
      left
      have hex : ∀ x : Fin 16, x ≠ 0 → ∃ v : Fin 16, v ≠ 0 ∧ dot4 v.val x.val = true := by decide
      rcases hex e0 he0_ne with ⟨v, hvne, hve0⟩
      refine ⟨v, hvne, fun d hd => ?_⟩
      by_cases hde0 : d = e0
      · subst hde0; exact hve0
      · exfalso
        have := List.find?_eq_none.mp h1 d (List.mem_finRange d)
        simp [hd, hde0] at this
    | some e1 =>
      have h1p := List.find?_some h1
      simp only [Bool.and_eq_true, bne_iff_ne] at h1p
      rcases h1p with ⟨hBe1, he1_ne0⟩
      have he1_nz : e1 ≠ 0 := fun h => by subst h; rw [hB0] at hBe1; contradiction
      by_cases ht12 : B (xor16 e0 e1) = true
      · right; left; exact ⟨e0, e1, hBe0, hBe1, ht12⟩
      · let inSpan2 (d : Fin 16) : Bool := d == 0 || d == e0 || d == e1 || d == xor16 e0 e1
        match h2 : (List.finRange 16).find? (fun d => B d && !inSpan2 d) with
        | none =>
          left
          have hex : ∀ a b : Fin 16, a ≠ 0 → b ≠ 0 → b ≠ a →
              ∃ v : Fin 16, v ≠ 0 ∧ dot4 v.val a.val = true ∧ dot4 v.val b.val = true := by decide
          rcases hex e0 e1 he0_ne he1_nz he1_ne0 with ⟨v, hvne, hva, hvb⟩
          refine ⟨v, hvne, fun d hd => ?_⟩
          have hns : inSpan2 d = true := by
            cases hs : inSpan2 d
            · exfalso; have := List.find?_eq_none.mp h2 d (List.mem_finRange d); simp [hd, hs] at this
            · rfl
          simp only [inSpan2, Bool.or_eq_true, beq_iff_eq] at hns
          rcases hns with ((h0' | h1') | h2') | h3'
          · subst h0'; rw [hB0] at hd; contradiction
          · subst h1'; exact hva
          · subst h2'; exact hvb
          · subst h3'; exact absurd hd ht12
        | some e2 =>
          have h2p := List.find?_some h2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2p
          rcases h2p with ⟨hBe2, he2_ns⟩
          by_cases ht02 : B (xor16 e0 e2) = true
          · right; left; exact ⟨e0, e2, hBe0, hBe2, ht02⟩
          by_cases ht12' : B (xor16 e1 e2) = true
          · right; left; exact ⟨e1, e2, hBe1, hBe2, ht12'⟩
          let inSpan3 (d : Fin 16) : Bool :=
            inSpan2 d || d == e2 || d == xor16 e0 e2 || d == xor16 e1 e2 || d == xor16 (xor16 e0 e1) e2
          match h3 : (List.finRange 16).find? (fun d => B d && !inSpan3 d) with
          | none =>
            left
            have hex : ∀ a b c : Fin 16, a ≠ 0 → b ≠ 0 → b ≠ a →
                (c == 0 || c == a || c == b || c == xor16 a b) = false →
                ∃ v : Fin 16, v ≠ 0 ∧ dot4 v.val a.val = true ∧ dot4 v.val b.val = true ∧
                  dot4 v.val c.val = true ∧ dot4 v.val (xor16 (xor16 a b) c).val = true := by decide
            rcases hex e0 e1 e2 he0_ne he1_nz he1_ne0 he2_ns with ⟨v, hvne, hva, hvb, hvc, hvabc⟩
            refine ⟨v, hvne, fun d hd => ?_⟩
            have hns : inSpan3 d = true := by
              cases hs : inSpan3 d
              · exfalso; have := List.find?_eq_none.mp h3 d (List.mem_finRange d); simp [hd, hs] at this
              · rfl
            simp only [inSpan3, inSpan2, Bool.or_eq_true, beq_iff_eq] at hns
            rcases hns with ((((((h0' | h1') | h2') | h3') | h4') | h5') | h6') | h7'
            · subst h0'; rw [hB0] at hd; contradiction
            · subst h1'; exact hva
            · subst h2'; exact hvb
            · subst h3'; exact absurd hd ht12
            · subst h4'; exact hvc
            · subst h5'; exact absurd hd ht02
            · subst h6'; exact absurd hd ht12'
            · subst h7'; exact hvabc
          | some e3 =>
            have h3p := List.find?_some h3
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3p
            rcases h3p with ⟨hBe3, he3_ns⟩
            by_cases ht03 : B (xor16 e0 e3) = true
            · right; left; exact ⟨e0, e3, hBe0, hBe3, ht03⟩
            by_cases ht13 : B (xor16 e1 e3) = true
            · right; left; exact ⟨e1, e3, hBe1, hBe3, ht13⟩
            by_cases ht23 : B (xor16 e2 e3) = true
            · right; left; exact ⟨e2, e3, hBe2, hBe3, ht23⟩
            have hbasis : isBasis16 e0 e1 e2 e3 = true := by
              have hne_xor : ∀ u v : Fin 16, u ≠ v → xor16 u v ≠ 0 := by
                intro u v huv h0; apply huv
                have : ∀ a b : Fin 16, xor16 a b = 0 → a = b := by decide
                exact this u v h0
              have he2_not : e2 ≠ 0 ∧ e2 ≠ e0 ∧ e2 ≠ e1 ∧ e2 ≠ xor16 e0 e1 := by
                simp only [inSpan2, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he2_ns
                exact ⟨he2_ns.1.1.1, he2_ns.1.1.2, he2_ns.1.2, he2_ns.2⟩
              have he3_not : e3 ≠ 0 ∧ e3 ≠ e0 ∧ e3 ≠ e1 ∧ e3 ≠ xor16 e0 e1 ∧
                  e3 ≠ e2 ∧ e3 ≠ xor16 e0 e2 ∧ e3 ≠ xor16 e1 e2 ∧ e3 ≠ xor16 (xor16 e0 e1) e2 := by
                simp only [inSpan3, inSpan2, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he3_ns
                exact ⟨he3_ns.1.1.1.1.1.1.1, he3_ns.1.1.1.1.1.1.2, he3_ns.1.1.1.1.1.2, he3_ns.1.1.1.1.2,
                       he3_ns.1.1.1.2, he3_ns.1.1.2, he3_ns.1.2, he3_ns.2⟩
              rw [isBasis16, List.all_eq_true]
              intro x _
              simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
              match hx : x.val, x.isLt with
              | 0, _ => left; rfl
              | 1, _ => right; simp [linMap16, hx, xor16_zero_right]; exact he0_ne
              | 2, _ => right; simp [linMap16, hx, xor16_zero_right, xor16_zero_left]; exact he1_nz
              | 3, _ => right; simp [linMap16, hx, xor16_zero_right]; exact hne_xor e0 e1 he1_ne0.symm
              | 4, _ => right; simp [linMap16, hx, xor16_zero_right, xor16_zero_left]; exact he2_not.1
              | 5, _ => right; simp [linMap16, hx, xor16_zero_right]; rw [xor16_comm]; exact hne_xor e2 e0 he2_not.2.1
              | 6, _ => right; simp [linMap16, hx, xor16_zero_right, xor16_zero_left]; rw [xor16_comm]; exact hne_xor e2 e1 he2_not.2.2.1
              | 7, _ => right; simp [linMap16, hx, xor16_zero_right]; rw [xor16_comm]; exact hne_xor e2 (xor16 e0 e1) he2_not.2.2.2
              | 8, _ => right; simp [linMap16, hx, xor16_zero_left]; exact he3_not.1
              | 9, _ => right; simp [linMap16, hx, xor16_zero_right, xor16_zero_left]; rw [xor16_comm]; exact hne_xor e3 e0 he3_not.2.1
              | 10, _ => right; simp [linMap16, hx, xor16_zero_left]; rw [xor16_comm]; exact hne_xor e3 e1 he3_not.2.2.1
              | 11, _ => right; simp [linMap16, hx, xor16_zero_left]; rw [xor16_comm]; exact hne_xor e3 (xor16 e0 e1) he3_not.2.2.2.1
              | 12, _ => right; simp [linMap16, hx, xor16_zero_left]; rw [xor16_comm]; exact hne_xor e3 e2 he3_not.2.2.2.2.1
              | 13, _ =>
                right; simp [linMap16, hx, xor16_zero_right]
                have hre : xor16 e0 (xor16 e2 e3) = xor16 e3 (xor16 e0 e2) := by
                  rw [xor16_comm e2 e3, ← xor16_assoc, xor16_comm e0 e3, xor16_assoc]
                rw [hre]; exact hne_xor e3 (xor16 e0 e2) he3_not.2.2.2.2.2.1
              | 14, _ =>
                right; simp [linMap16, hx, xor16_zero_left]
                have hre : xor16 e1 (xor16 e2 e3) = xor16 e3 (xor16 e1 e2) := by
                  rw [xor16_comm e2 e3, ← xor16_assoc, xor16_comm e1 e3, xor16_assoc]
                rw [hre]; exact hne_xor e3 (xor16 e1 e2) he3_not.2.2.2.2.2.2.1
              | 15, _ =>
                right; simp [linMap16, hx]
                have hre : xor16 (xor16 e0 e1) (xor16 e2 e3) = xor16 e3 (xor16 (xor16 e0 e1) e2) := by
                  rw [xor16_comm e2 e3, ← xor16_assoc, xor16_comm (xor16 e0 e1) e3, xor16_assoc]
                rw [hre]; exact hne_xor e3 (xor16 (xor16 e0 e1) e2) he3_not.2.2.2.2.2.2.2
              | k + 16, hlt => omega
            by_cases hcl : B (xor16 (xor16 e0 e1) (xor16 e2 e3)) = true
            · right; right; exact ⟨e0, e1, e2, e3, hbasis, hBe0, hBe1, hBe2, hBe3, hcl⟩
            · left
              let Tinv := linMapInv e0 e1 e2 e3
              have hTinv_xor : ∀ x y : Fin 16, Tinv (xor16 x y) = xor16 (Tinv x) (Tinv y) := by
                intro x y
                apply linMap16_inj_of_basis e0 e1 e2 e3 hbasis
                rw [linMap16_xor, linMapInv_right e0 e1 e2 e3 hbasis, linMapInv_right e0 e1 e2 e3 hbasis,
                    linMapInv_right e0 e1 e2 e3 hbasis]
              let vval : Nat :=
                (if dot4 15 (Tinv ⟨1, by decide⟩).val then 1 else 0) +
                2 * (if dot4 15 (Tinv ⟨2, by decide⟩).val then 1 else 0) +
                4 * (if dot4 15 (Tinv ⟨4, by decide⟩).val then 1 else 0) +
                8 * (if dot4 15 (Tinv ⟨8, by decide⟩).val then 1 else 0)
              have hvlt : vval < 16 := by
                simp only [vval]
                cases dot4 15 (Tinv ⟨1, by decide⟩).val <;> cases dot4 15 (Tinv ⟨2, by decide⟩).val <;>
                cases dot4 15 (Tinv ⟨4, by decide⟩).val <;> cases dot4 15 (Tinv ⟨8, by decide⟩).val <;> decide
              let v : Fin 16 := ⟨vval, hvlt⟩
              have hv_eval : ∀ x : Fin 16, dot4 v.val x.val = dot4 15 (Tinv x).val := by
                have hbit : ∀ (x : Fin 16),
                    x = linMap16 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩ x := by decide
                have hTinv0 : Tinv 0 = 0 := by
                  apply linMap16_inj_of_basis e0 e1 e2 e3 hbasis
                  rw [linMapInv_right e0 e1 e2 e3 hbasis]; simp [linMap16, xor16_zero_right]
                have hdot_v : ∀ (b0 b1 b2 b3 : Bool) (c : Nat), c ∈ [1, 2, 4, 8] →
                    dot4 ((if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
                          4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0)) c =
                    (if c == 1 then b0 else if c == 2 then b1 else if c == 4 then b2 else b3) := by decide
                intro x
                let x0 : Fin 16 := if (x.val &&& 1) == 1 then ⟨1, by decide⟩ else 0
                let x1 : Fin 16 := if ((x.val >>> 1) &&& 1) == 1 then ⟨2, by decide⟩ else 0
                let x2 : Fin 16 := if ((x.val >>> 2) &&& 1) == 1 then ⟨4, by decide⟩ else 0
                let x3 : Fin 16 := if ((x.val >>> 3) &&& 1) == 1 then ⟨8, by decide⟩ else 0
                have hx_eq : x = xor16 (xor16 x0 x1) (xor16 x2 x3) := hbit x
                rw [hx_eq, hTinv_xor, hTinv_xor, hTinv_xor]
                have hdx : ∀ a b : Fin 16, dot4 v.val (xor16 a b).val = xor (dot4 v.val a.val) (dot4 v.val b.val) :=
                  fun a b => dot4_xor_right v.val a.val b.val a.isLt b.isLt v.isLt
                have hd15 : ∀ a b : Fin 16, dot4 15 (xor16 a b).val = xor (dot4 15 a.val) (dot4 15 b.val) :=
                  fun a b => dot4_xor_right 15 a.val b.val a.isLt b.isLt (by decide)
                rw [hdx, hdx, hdx, hd15, hd15, hd15]
                have h0 : dot4 v.val 0 = false := by
                  have : ∀ w : Fin 16, dot4 w.val 0 = false := by decide
                  exact this v
                have hc0 : dot4 v.val x0.val = dot4 15 (Tinv x0).val := by
                  simp only [x0]; split
                  · exact hdot_v _ _ _ _ 1 (by simp)
                  · rw [hTinv0]; change dot4 v.val 0 = dot4 15 0; rw [h0]; rfl
                have hc1 : dot4 v.val x1.val = dot4 15 (Tinv x1).val := by
                  simp only [x1]; split
                  · exact hdot_v _ _ _ _ 2 (by simp)
                  · rw [hTinv0]; change dot4 v.val 0 = dot4 15 0; rw [h0]; rfl
                have hc2 : dot4 v.val x2.val = dot4 15 (Tinv x2).val := by
                  simp only [x2]; split
                  · exact hdot_v _ _ _ _ 4 (by simp)
                  · rw [hTinv0]; change dot4 v.val 0 = dot4 15 0; rw [h0]; rfl
                have hc3 : dot4 v.val x3.val = dot4 15 (Tinv x3).val := by
                  simp only [x3]; split
                  · exact hdot_v _ _ _ _ 8 (by simp)
                  · rw [hTinv0]; change dot4 v.val 0 = dot4 15 0; rw [h0]; rfl
                rw [hc0, hc1, hc2, hc3]
              have hvne : v ≠ 0 := by
                intro hv0
                have h1 := hv_eval e0
                have hTe0 : Tinv e0 = ⟨1, by decide⟩ := by
                  have : linMap16 e0 e1 e2 e3 ⟨1, by decide⟩ = e0 := by simp [linMap16, xor16_zero_right]
                  rw [← this]; exact linMapInv_left e0 e1 e2 e3 hbasis ⟨1, by decide⟩
                rw [hv0, hTe0] at h1
                change dot4 0 e0.val = dot4 15 1 at h1
                have : dot4 0 e0.val = false := by
                  have : ∀ w : Fin 16, dot4 0 w.val = false := by decide
                  exact this e0
                rw [this] at h1; exact Bool.noConfusion h1
              refine ⟨v, hvne, fun x hBx => ?_⟩
              rw [hv_eval x]
              let k := Tinv x
              have hxk : linMap16 e0 e1 e2 e3 k = x := linMapInv_right e0 e1 e2 e3 hbasis x
              rw [← hxk] at hBx
              change dot4 15 k.val = true
              match hk : k.val, k.isLt with
              | 0, _ => simp [linMap16, hk, xor16_zero_right] at hBx; rw [hB0] at hBx; contradiction
              | 1, _ => rfl
              | 2, _ => rfl
              | 3, _ => simp [linMap16, hk, xor16_zero_right] at hBx; exact absurd hBx ht12
              | 4, _ => rfl
              | 5, _ => simp [linMap16, hk, xor16_zero_right] at hBx; exact absurd hBx ht02
              | 6, _ => simp [linMap16, hk, xor16_zero_right, xor16_zero_left] at hBx; exact absurd hBx ht12'
              | 7, _ => rfl
              | 8, _ => rfl
              | 9, _ => simp [linMap16, hk, xor16_zero_right, xor16_zero_left] at hBx; exact absurd hBx ht03
              | 10, _ => simp [linMap16, hk, xor16_zero_left] at hBx; exact absurd hBx ht13
              | 11, _ => rfl
              | 12, _ => simp [linMap16, hk, xor16_zero_left] at hBx; exact absurd hBx ht23
              | 13, _ => rfl
              | 14, _ => rfl
              | 15, _ => simp [linMap16, hk] at hBx; exact absurd hBx hcl
              | m + 16, hlt => omega

/-- MASTER RIGIDITY THEOREM FOR F_2^4 (ZERO Classical.choice!):
    Every subset A of F_2^4 with |A| >= 6 avoiding a set of nonzero differences B
    is dominated by a half-cube normal vector v != 0 with <v, d> = 1 for ALL d in B! -/
theorem f2_4_card_ge_6_halfcube_dom (A B : Fin 16 → Bool) (hB0 : B 0 = false)
    (hcard : card16 A ≥ 6) (hav : ∀ d : Fin 16, B d = true → Avoids16 A d) :
    ∃ v : Fin 16, v ≠ 0 ∧ ∀ d : Fin 16, B d = true → dot4 v.val d.val = true := by
  rcases f2_4_odd_cycle_or_normal B hB0 with hnorm | htri | hcl
  · exact hnorm
  · rcases htri with ⟨d1, d2, h1, h2, h3⟩
    have hle := avoids_triangle_card_le_4 A d1 d2 (hav d1 h1) (hav d2 h2) (hav _ h3)
    omega
  · rcases hcl with ⟨e0, e1, e2, e3, hb, h0, h1, h2, h3, hsum⟩
    have hle := avoids_clebsch_basis_card_le_5 A e0 e1 e2 e3 hb (hav e0 h0) (hav e1 h1) (hav e2 h2) (hav e3 h3) (hav _ hsum)
    omega

end Z4Cap128
