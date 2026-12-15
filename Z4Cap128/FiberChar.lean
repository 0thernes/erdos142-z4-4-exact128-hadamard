/-
  Z4Cap128.FiberChar
  Exact Fiber-Difference Characterization of 4-AP-Free Subsets in (Z/4Z)^n (all n >= 1).
  Zero Mathlib, zero Classical.choice.
-/
namespace Z4Cap128

/-- Elements of (Z/4Z)^n as functions Fin n -> Fin 4. -/
abbrev Vec4 (n : Nat) := Fin n → Fin 4

/-- Coordinatewise addition in (Z/4Z)^n. -/
def add4 {n : Nat} (x y : Vec4 n) : Vec4 n :=
  fun i => ⟨((x i).val + (y i).val) % 4, Nat.mod_lt _ (by omega)⟩

/-- Scalar multiplication by k in (Z/4Z)^n. -/
def smul4 {n : Nat} (k : Nat) (d : Vec4 n) : Vec4 n :=
  fun i => ⟨(k * (d i).val) % 4, Nat.mod_lt _ (by omega)⟩

/-- A non-degenerate 4-term arithmetic progression in (Z/4Z)^n has 4 pairwise distinct terms. -/
def Is4AP {n : Nat} (a d : Vec4 n) : Prop :=
  let x0 := a
  let x1 := add4 a d
  let x2 := add4 a (smul4 2 d)
  let x3 := add4 a (smul4 3 d)
  x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3

/-- A subset S of (Z/4Z)^n is 4-AP-free iff it contains no non-degenerate 4-AP. -/
def Is4APFree {n : Nat} (S : Vec4 n → Bool) : Prop :=
  ∀ a d : Vec4 n, Is4AP a d →
    ¬ (S a = true ∧ S (add4 a d) = true ∧ S (add4 a (smul4 2 d)) = true ∧ S (add4 a (smul4 3 d)) = true)

/-- Elements of F_2^n as Boolean vectors. -/
abbrev Vec2 (n : Nat) := Fin n → Bool

def xor2 {n : Nat} (u v : Vec2 n) : Vec2 n := fun i => xor (u i) (v i)

/-- Parity bit p_i = x_i mod 2. -/
def parityBit {n : Nat} (x : Vec4 n) : Vec2 n := fun i => (x i).val % 2 == 1

/-- Quotient (high) bit q_i = x_i / 2. -/
def highBit {n : Nat} (x : Vec4 n) : Vec2 n := fun i => (x i).val / 2 == 1

/-- Reconstruct (p + 2*q) in (Z/4Z)^n from parity p and high bit q. -/
def pack4 {n : Nat} (p q : Vec2 n) : Vec4 n :=
  fun i => ⟨(if p i then 1 else 0) + 2 * (if q i then 1 else 0), by cases p i <;> cases q i <;> decide⟩

theorem pack4_parity {n : Nat} (p q : Vec2 n) : parityBit (pack4 p q) = p := by
  funext i; simp only [parityBit, pack4]; cases p i <;> cases q i <;> rfl

theorem pack4_high {n : Nat} (p q : Vec2 n) : highBit (pack4 p q) = q := by
  funext i; simp only [highBit, pack4]; cases p i <;> cases q i <;> rfl

private theorem pack4_unpack_coord (c : Fin 4) :
    (if (c.val % 2 == 1) then 1 else 0) + 2 * (if (c.val / 2 == 1) then 1 else 0) = c.val := by
  have hdec : ∀ x : Fin 4,
      (if (x.val % 2 == 1) then 1 else 0) + 2 * (if (x.val / 2 == 1) then 1 else 0) = x.val := by decide
  exact hdec c

theorem pack4_unpack {n : Nat} (x : Vec4 n) : pack4 (parityBit x) (highBit x) = x := by
  funext i; apply Fin.ext
  exact pack4_unpack_coord (x i)

/-- Fiber slice A_p = { q in F_2^n : pack4 p q in S }. -/
def fiber {n : Nat} (S : Vec4 n → Bool) (p : Vec2 n) : Vec2 n → Bool :=
  fun q => S (pack4 p q)

/-- Difference set membership: delta in D(A) iff exists q with q in A and q ^ delta in A. -/
def InDiffSet {n : Nat} (A : Vec2 n → Bool) (delta : Vec2 n) : Prop :=
  ∃ q : Vec2 n, A q = true ∧ A (xor2 q delta) = true

/-- Helper on single Fin 4 coordinates: checking 2*d = 0 mod 4 iff d is even. -/
private theorem coord_twice_zero (x : Fin 4) : (2 * x.val) % 4 = 0 ↔ x.val % 2 = 0 := by
  match h : x.val, x.isLt with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | k + 4, hlt => omega

/-- Key arithmetic on Fin 4: a + 2d flips high bit by parity(d) and preserves parity(a). -/
private theorem add_two_d_coord (a d : Fin 4) :
    ((a.val + (2 * d.val) % 4) % 4) % 2 = a.val % 2 ∧
    ((a.val + (2 * d.val) % 4) % 4) / 2 = (if xor (a.val / 2 == 1) (d.val % 2 == 1) then 1 else 0) := by
  match ha : a.val, a.isLt, hd : d.val, d.isLt with
  | 0, _, 0, _ => simp
  | 0, _, 1, _ => simp
  | 0, _, 2, _ => simp
  | 0, _, 3, _ => simp
  | 1, _, 0, _ => simp
  | 1, _, 1, _ => simp
  | 1, _, 2, _ => simp
  | 1, _, 3, _ => simp
  | 2, _, 0, _ => simp
  | 2, _, 1, _ => simp
  | 2, _, 2, _ => simp
  | 2, _, 3, _ => simp
  | 3, _, 0, _ => simp
  | 3, _, 1, _ => simp
  | 3, _, 2, _ => simp
  | 3, _, 3, _ => simp
  | k + 4, hlt, _, _ => omega
  | _, _, k + 4, hlt => omega

/-- Key arithmetic on Fin 4: a + 3d = (a + d) + 2d, flipping high bit of (a+d) by parity(d). -/
private theorem add_three_d_coord (a d : Fin 4) :
    ((a.val + (3 * d.val) % 4) % 4) % 2 = ((a.val + d.val) % 4) % 2 ∧
    ((a.val + (3 * d.val) % 4) % 4) / 2 =
      (if xor (((a.val + d.val) % 4) / 2 == 1) (d.val % 2 == 1) then 1 else 0) ∧
    (((a.val + d.val) % 4) % 2 == 1) = xor (a.val % 2 == 1) (d.val % 2 == 1) := by
  match ha : a.val, a.isLt, hd : d.val, d.isLt with
  | 0, _, 0, _ => simp
  | 0, _, 1, _ => simp
  | 0, _, 2, _ => simp
  | 0, _, 3, _ => simp
  | 1, _, 0, _ => simp
  | 1, _, 1, _ => simp
  | 1, _, 2, _ => simp
  | 1, _, 3, _ => simp
  | 2, _, 0, _ => simp
  | 2, _, 1, _ => simp
  | 2, _, 2, _ => simp
  | 2, _, 3, _ => simp
  | 3, _, 0, _ => simp
  | 3, _, 1, _ => simp
  | 3, _, 2, _ => simp
  | 3, _, 3, _ => simp
  | k + 4, hlt, _, _ => omega
  | _, _, k + 4, hlt => omega

/-- Exact single-coordinate solution d for transforming (p1, q1) to (p2, q2). -/
private def solveStepCoord (p1 q1 p2 q2 : Bool) : Fin 4 :=
  let a := (if p1 then 1 else 0) + 2 * (if q1 then 1 else 0)
  let b := (if p2 then 1 else 0) + 2 * (if q2 then 1 else 0)
  ⟨(b + 4 - a) % 4, Nat.mod_lt _ (by omega)⟩

private theorem solveStepCoord_props (p1 q1 p2 q2 : Bool) :
    let a := (if p1 then 1 else 0) + 2 * (if q1 then 1 else 0)
    let b := (if p2 then 1 else 0) + 2 * (if q2 then 1 else 0)
    let d := (solveStepCoord p1 q1 p2 q2).val
    (a + d) % 4 = b ∧
    (d % 2 == 1) = xor p1 p2 ∧
    (a + (2 * d) % 4) % 4 = (if p1 then 1 else 0) + 2 * (if xor q1 (xor p1 p2) then 1 else 0) ∧
    (a + (3 * d) % 4) % 4 = (if p2 then 1 else 0) + 2 * (if xor q2 (xor p1 p2) then 1 else 0) := by
  cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> decide

/-- MASTER THEOREM 1 (All n >= 1):
    A subset S of (Z/4Z)^n is 4-AP-free IF AND ONLY IF for every pair of distinct fibers
    p1 != p2 in F_2^n, the difference p1 ^ p2 does NOT lie in both D(A_{p1}) and D(A_{p2}). -/
theorem is4APFree_iff_fiber_diff {n : Nat} (S : Vec4 n → Bool) :
    Is4APFree S ↔
      ∀ p1 p2 : Vec2 n, p1 ≠ p2 →
        ¬ (InDiffSet (fiber S p1) (xor2 p1 p2) ∧ InDiffSet (fiber S p2) (xor2 p1 p2)) := by
  constructor
  · intro hfree p1 p2 hne ⟨⟨q1, hq1, hq1'⟩, ⟨q2, hq2, hq2'⟩⟩
    let a : Vec4 n := pack4 p1 q1
    let d : Vec4 n := fun i => solveStepCoord (p1 i) (q1 i) (p2 i) (q2 i)
    have hx1 : add4 a d = pack4 p2 q2 := by
      funext i; apply Fin.ext
      exact (solveStepCoord_props (p1 i) (q1 i) (p2 i) (q2 i)).1
    have hx2 : add4 a (smul4 2 d) = pack4 p1 (xor2 q1 (xor2 p1 p2)) := by
      funext i; apply Fin.ext
      exact (solveStepCoord_props (p1 i) (q1 i) (p2 i) (q2 i)).2.2.1
    have hx3 : add4 a (smul4 3 d) = pack4 p2 (xor2 q2 (xor2 p1 p2)) := by
      funext i; apply Fin.ext
      exact (solveStepCoord_props (p1 i) (q1 i) (p2 i) (q2 i)).2.2.2
    have hap : Is4AP a d := by
      -- Since p1 != p2, pack4 p1 _ != pack4 p2 _, and xor2 q (xor2 p1 p2) != q
      have hne_q : ∀ q : Vec2 n, q ≠ xor2 q (xor2 p1 p2) := by
        intro q heq
        apply hne; funext i
        have hi := congrFun heq i
        simp only [xor2] at hi
        cases h1 : p1 i <;> cases h2 : p2 i <;> cases h3 : q i <;> rw [h1, h2, h3] at hi <;> first | rfl | contradiction
      have h01 : a ≠ add4 a d := by
        rw [hx1]; intro heq; apply hne
        have := congrArg parityBit heq; rw [pack4_parity, pack4_parity] at this; exact this
      have h02 : a ≠ add4 a (smul4 2 d) := by
        rw [hx2]; intro heq; apply hne_q q1
        have := congrArg highBit heq; rw [pack4_high, pack4_high] at this; exact this
      have h03 : a ≠ add4 a (smul4 3 d) := by
        rw [hx3]; intro heq; apply hne
        have := congrArg parityBit heq; rw [pack4_parity, pack4_parity] at this; exact this
      have h12 : add4 a d ≠ add4 a (smul4 2 d) := by
        rw [hx1, hx2]; intro heq; apply hne
        have := congrArg parityBit heq; rw [pack4_parity, pack4_parity] at this; exact this.symm
      have h13 : add4 a d ≠ add4 a (smul4 3 d) := by
        rw [hx1, hx3]; intro heq; apply hne_q q2
        have := congrArg highBit heq; rw [pack4_high, pack4_high] at this; exact this
      have h23 : add4 a (smul4 2 d) ≠ add4 a (smul4 3 d) := by
        rw [hx2, hx3]; intro heq; apply hne
        have := congrArg parityBit heq; rw [pack4_parity, pack4_parity] at this; exact this
      exact ⟨h01, h02, h03, h12, h13, h23⟩
    exact hfree a d hap ⟨hq1, by rw [hx1]; exact hq2, by rw [hx2]; exact hq1', by rw [hx3]; exact hq2'⟩
  · intro hfib a d hap ⟨ha, hx1, hx2, hx3⟩
    let p1 := parityBit a
    let q1 := highBit a
    let p2 := parityBit (add4 a d)
    let q2 := highBit (add4 a d)
    have hpd : xor2 p1 p2 = parityBit d := by
      funext i
      have h3 := (add_three_d_coord (a i) (d i)).2.2
      simp only [xor2, p1, p2, parityBit, add4]
      rw [h3]
      cases (a i).val % 2 == 1 <;> cases (d i).val % 2 == 1 <;> rfl
    have hne : p1 ≠ p2 := by
      intro heq
      -- If p1 = p2 then parityBit d = false everywhere, so 2*d = 0, contradicting a != a + 2d
      apply hap.2.1
      funext i; apply Fin.ext
      have hi : (parityBit d) i = false := by
        rw [← hpd, heq]; simp [xor2]
      simp only [parityBit] at hi
      have h2d : (2 * (d i).val) % 4 = 0 := by
        have hdec : ∀ x : Fin 4, (x.val % 2 == 1) = false → (2 * x.val) % 4 = 0 := by decide
        exact hdec (d i) hi
      simp only [add4, smul4, h2d, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (a i).isLt).symm
    have hq1 : fiber S p1 q1 = true := by
      simp only [fiber, p1, q1, pack4_unpack]; exact ha
    have hq2 : fiber S p2 q2 = true := by
      simp only [fiber, p2, q2, pack4_unpack]; exact hx1
    have hpack2 : pack4 p1 (xor2 q1 (xor2 p1 p2)) = add4 a (smul4 2 d) := by
      rw [hpd]; funext i; apply Fin.ext
      have hdec : ∀ (x y : Fin 4),
          (if (x.val % 2 == 1) then 1 else 0) +
          2 * (if xor (x.val / 2 == 1) (y.val % 2 == 1) then 1 else 0) =
          (x.val + (2 * y.val) % 4) % 4 := by decide
      exact hdec (a i) (d i)
    have hpack3 : pack4 p2 (xor2 q2 (xor2 p1 p2)) = add4 a (smul4 3 d) := by
      rw [hpd]; funext i; apply Fin.ext
      have hdec : ∀ (x y : Fin 4),
          (if (((x.val + y.val) % 4) % 2 == 1) then 1 else 0) +
          2 * (if xor (((x.val + y.val) % 4) / 2 == 1) (y.val % 2 == 1) then 1 else 0) =
          (x.val + (3 * y.val) % 4) % 4 := by decide
      exact hdec (a i) (d i)
    have hq1' : fiber S p1 (xor2 q1 (xor2 p1 p2)) = true := by
      simp only [fiber, hpack2]; exact hx2
    have hq2' : fiber S p2 (xor2 q2 (xor2 p1 p2)) = true := by
      simp only [fiber, hpack3]; exact hx3
    exact hfib p1 p2 hne ⟨⟨q1, hq1, hq1'⟩, ⟨q2, hq2, hq2'⟩⟩

end Z4Cap128
