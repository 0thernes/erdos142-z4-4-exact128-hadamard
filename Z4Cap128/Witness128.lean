/-
  Z4Cap128.Witness128
  Explicit 128-element 4-AP-free subset of (Z/4Z)^4 (value known from Elsholtz and Pach).
  No Mathlib. See VerifyAxioms.lean for dependencies by declaration.
-/
import Z4Cap128.FiberChar

namespace Z4Cap128

/-- Encode a 4-bit vector Fin 4 -> Bool into Nat < 16. -/
def vec2ToNat4 (v : Vec2 4) : Nat :=
  (if v 0 then 1 else 0) +
  2 * (if v 1 then 1 else 0) +
  4 * (if v 2 then 1 else 0) +
  8 * (if v 3 then 1 else 0)

def nat4ToVec2 (x : Nat) : Vec2 4 :=
  fun i => (x >>> i.val) &&& 1 == 1

theorem vec2ToNat4_lt (v : Vec2 4) : vec2ToNat4 v < 16 := by
  simp only [vec2ToNat4]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide

theorem nat4ToVec2_vec2ToNat4 (v : Vec2 4) : nat4ToVec2 (vec2ToNat4 v) = v := by
  funext i
  simp only [nat4ToVec2, vec2ToNat4]
  match i with
  | ⟨0, _⟩ => cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;> simp [h0]
  | ⟨1, _⟩ => cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;> simp [h1]
  | ⟨2, _⟩ => cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;> simp [h2]
  | ⟨3, _⟩ => cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;> simp [h3]

theorem vec2ToNat4_nat4ToVec2 (x : Nat) (hx : x < 16) : vec2ToNat4 (nat4ToVec2 x) = x := by
  match x, hx with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | k + 16, h => omega

theorem vec2ToNat4_xor (u v : Vec2 4) : vec2ToNat4 (xor2 u v) = (vec2ToNat4 u) ^^^ (vec2ToNat4 v) := by
  have hu := vec2ToNat4_lt u; have hv := vec2ToNat4_lt v
  rw [← nat4ToVec2_vec2ToNat4 u, ← nat4ToVec2_vec2ToNat4 v]
  generalize vec2ToNat4 u = a at hu ⊢
  generalize vec2ToNat4 v = b at hv ⊢
  rw [vec2ToNat4_nat4ToVec2 a hu, vec2ToNat4_nat4ToVec2 b hv]
  have hdec : ∀ a' b' : Fin 16, vec2ToNat4 (xor2 (nat4ToVec2 a'.val) (nat4ToVec2 b'.val)) = a'.val ^^^ b'.val := by
    decide
  exact hdec ⟨a, hu⟩ ⟨b, hv⟩

/-- F_2 dot product on 4-bit integers. -/
def dot4 (a b : Nat) : Bool :=
  let c := a &&& b
  let b0 := (c &&& 1) == 1
  let b1 := ((c >>> 1) &&& 1) == 1
  let b2 := ((c >>> 2) &&& 1) == 1
  let b3 := ((c >>> 3) &&& 1) == 1
  xor (xor b0 b1) (xor b2 b3)

theorem dot4_xor_right (v a b : Nat) (ha : a < 16) (hb : b < 16) (hv : v < 16) :
    dot4 v (a ^^^ b) = xor (dot4 v a) (dot4 v b) := by
  have hdec : ∀ v' a' b' : Fin 16, dot4 v'.val (a'.val ^^^ b'.val) = xor (dot4 v'.val a'.val) (dot4 v'.val b'.val) := by
    decide
  exact hdec ⟨v, hv⟩ ⟨a, ha⟩ ⟨b, hb⟩

/-- Explicit 16 half-cube normal vectors achieving exact size 128 in (Z/4Z)^4. -/
def vp128 (p : Nat) : Nat :=
  match p with
  | 0 => 11 | 1 => 11 | 2 => 5  | 3 => 5
  | 4 => 7  | 5 => 7  | 6 => 1  | 7 => 1
  | 8 => 3  | 9 => 3  | 10 => 9 | 11 => 9
  | 12 => 13 | 13 => 13 | 14 => 15 | _ => 15

/-- The explicit 128-element 4-AP-free subset S128 of (Z/4Z)^4:
    in parity fiber p in F_2^4, take the half-cube { q : <vp128(p), q> = 0 }. -/
def S128 (x : Vec4 4) : Bool :=
  !(dot4 (vp128 (vec2ToNat4 (parityBit x))) (vec2ToNat4 (highBit x)))

/-- Encode Vec4 4 to Nat < 256 via p + 16*q. -/
def vec4ToNat256 (x : Vec4 4) : Nat :=
  vec2ToNat4 (parityBit x) + 16 * vec2ToNat4 (highBit x)

def nat256ToVec4 (m : Nat) : Vec4 4 :=
  pack4 (nat4ToVec2 (m % 16)) (nat4ToVec2 (m / 16))

/-- Cardinality of a subset of (Z/4Z)^4 via sum over Fin 256. -/
def cardZ4_4 (S : Vec4 4 → Bool) : Nat :=
  (List.range 256).foldl (fun acc m => if S (nat256ToVec4 m) then acc + 1 else acc) 0

theorem vp128_pairwise_compat :
    ∀ p1 p2 : Fin 16, p1 ≠ p2 →
      dot4 (vp128 p1.val) (p1.val ^^^ p2.val) = true ∨
      dot4 (vp128 p2.val) (p1.val ^^^ p2.val) = true := by
  decide

theorem S128_is4APFree : Is4APFree S128 := by
  rw [is4APFree_iff_fiber_diff]
  intro p1 p2 hne ⟨⟨q1, hq1, hq1'⟩, ⟨q2, hq2, hq2'⟩⟩
  have h1lt := vec2ToNat4_lt p1
  have h2lt := vec2ToNat4_lt p2
  have hne_n : (⟨vec2ToNat4 p1, h1lt⟩ : Fin 16) ≠ ⟨vec2ToNat4 p2, h2lt⟩ := by
    intro heq
    apply hne
    have hval : vec2ToNat4 p1 = vec2ToNat4 p2 := congrArg Fin.val heq
    rw [← nat4ToVec2_vec2ToNat4 p1, ← nat4ToVec2_vec2ToNat4 p2, hval]
  have hcomp := vp128_pairwise_compat ⟨vec2ToNat4 p1, h1lt⟩ ⟨vec2ToNat4 p2, h2lt⟩ hne_n
  have hvlt : ∀ p : Fin 16, vp128 p.val < 16 := by decide
  rcases hcomp with hd1 | hd2
  · simp only [fiber, S128, pack4_parity, pack4_high, Bool.not_eq_true'] at hq1 hq1'
    rw [vec2ToNat4_xor, vec2ToNat4_xor] at hq1'
    have hxor := dot4_xor_right (vp128 (vec2ToNat4 p1)) (vec2ToNat4 q1) (vec2ToNat4 p1 ^^^ vec2ToNat4 p2)
      (vec2ToNat4_lt q1) (by
        have hlt : ∀ a b : Fin 16, (a.val ^^^ b.val) < 16 := by decide
        exact hlt ⟨vec2ToNat4 p1, h1lt⟩ ⟨vec2ToNat4 p2, h2lt⟩)
      (hvlt ⟨vec2ToNat4 p1, h1lt⟩)
    rw [hxor, hq1, hd1] at hq1'
    contradiction
  · simp only [fiber, S128, pack4_parity, pack4_high, Bool.not_eq_true'] at hq2 hq2'
    rw [vec2ToNat4_xor, vec2ToNat4_xor] at hq2'
    have hxor := dot4_xor_right (vp128 (vec2ToNat4 p2)) (vec2ToNat4 q2) (vec2ToNat4 p1 ^^^ vec2ToNat4 p2)
      (vec2ToNat4_lt q2) (by
        have hlt : ∀ a b : Fin 16, (a.val ^^^ b.val) < 16 := by decide
        exact hlt ⟨vec2ToNat4 p1, h1lt⟩ ⟨vec2ToNat4 p2, h2lt⟩)
      (hvlt ⟨vec2ToNat4 p2, h2lt⟩)
    rw [hxor, hq2, hd2] at hq2'
    contradiction

private theorem S128_eval_nat (m : Nat) (hm : m < 256) :
    S128 (nat256ToVec4 m) = !(dot4 (vp128 (m % 16)) (m / 16)) := by
  simp only [S128, nat256ToVec4, pack4_parity, pack4_high]
  rw [vec2ToNat4_nat4ToVec2 (m % 16) (Nat.mod_lt _ (by omega)),
      vec2ToNat4_nat4ToVec2 (m / 16) (by omega)]

private def countS128Row (q : Nat) : Nat :=
  (List.range 16).foldl (fun a p => if !(dot4 (vp128 p) q) then a + 1 else a) 0

private theorem countS128_eq_128 :
    (List.range 16).foldl (fun acc q => acc + countS128Row q) 0 = 128 := by
  decide

theorem S128_card_eq_128 : cardZ4_4 S128 = 128 := by
  have heq : ∀ (l : List Nat), (∀ m ∈ l, m < 256) → ∀ acc,
      l.foldl (fun a m => if S128 (nat256ToVec4 m) then a + 1 else a) acc =
      l.foldl (fun a m => if !(dot4 (vp128 (m % 16)) (m / 16)) then a + 1 else a) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x t ih =>
      intro hlt acc
      simp only [List.foldl_cons]
      rw [S128_eval_nat x (hlt x (by simp))]
      exact ih (fun m hm => hlt m (by simp [hm])) _
  have hshift : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun a m => if !(dot4 (vp128 (m % 16)) (m / 16)) then a + 1 else a) init =
      init + l.foldl (fun a m => if !(dot4 (vp128 (m % 16)) (m / 16)) then a + 1 else a) 0 := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x t ih =>
      intro init; simp only [List.foldl_cons]
      cases hb : !(dot4 (vp128 (x % 16)) (x / 16))
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih init]
      · simp only [↓reduceIte]; rw [ih (init + 1), ih 1]; omega
  have hrow : ∀ q : Nat,
      ((List.range 16).map (fun p => 16 * q + p)).foldl (fun a m => if !(dot4 (vp128 (m % 16)) (m / 16)) then a + 1 else a) 0 =
      countS128Row q := by
    intro q
    have hmap : ∀ (l : List Nat) (acc : Nat), (∀ p ∈ l, p < 16) →
        (l.map (fun p => 16 * q + p)).foldl (fun a m => if !(dot4 (vp128 (m % 16)) (m / 16)) then a + 1 else a) acc =
        l.foldl (fun a p => if !(dot4 (vp128 p) q) then a + 1 else a) acc := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons p t ih =>
        intro acc hlt
        have hp := hlt p (by simp)
        have hmod : (16 * q + p) % 16 = p := by omega
        have hdiv : (16 * q + p) / 16 = q := by omega
        simp only [List.map_cons, List.foldl_cons, hmod, hdiv]
        exact ih _ (fun x hx => hlt x (by simp [hx]))
    exact hmap (List.range 16) 0 (fun p hp => List.mem_range.mp hp)
  have hblk : ∀ k : Nat,
      (List.range (16 * k)).foldl (fun a m => if !(dot4 (vp128 (m % 16)) (m / 16)) then a + 1 else a) 0 =
      (List.range k).foldl (fun acc q => acc + countS128Row q) 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have hm : 16 * (k + 1) = 16 * k + 16 := by omega
      rw [hm, List.range_add, List.foldl_append, hshift, ih, hrow k,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold cardZ4_4
  rw [heq (List.range 256) (fun m hm => List.mem_range.mp hm) 0]
  rw [show (256 : Nat) = 16 * 16 by rfl, hblk 16]
  exact countS128_eq_128

end Z4Cap128
