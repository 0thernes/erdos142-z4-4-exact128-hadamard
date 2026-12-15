/-
  Z4Cap128.Upper128
  Complete Pure-Kernel Proof of the Exact Value alpha_4((Z/4Z)^4) = 128:
    - Lower bound: explicit 128-element 4-AP-free set S128 (Witness128).
    - Upper bound: every 4-AP-free subset S of (Z/4Z)^4 has |S| <= 128,
      via Fiber-Difference Characterization, F_2^4 Clebsch Rigidity,
      GL(4, F_2) 2-transitivity, and a pure-kernel forward-checking DFS refutation.
  Zero Mathlib, zero Classical.choice, zero external SAT solver.
-/
import Z4Cap128.ClebschRigidity

namespace Z4Cap128

/-- Fiber of S subset (Z/4Z)^4 at parity p : Fin 16, viewed as Fin 16 -> Bool. -/
def fiber16 (S : Vec4 4 → Bool) (p : Fin 16) : Fin 16 → Bool :=
  fun q => S (pack4 (nat4ToVec2 p.val) (nat4ToVec2 q.val))

private theorem finRange16_eq :
    List.finRange 16 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
       ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩] := by
  decide

private theorem foldl_range16_eq_sum16 (h : Nat → Nat) :
    (List.range 16).foldl (fun acc m => acc + h m) 0 = sum16 (fun p => h p.val) := by
  rw [sum16, sumList16, finRange16_eq]
  simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil]

/-- Exact decomposition: cardZ4_4 S = sum_{p : Fin 16} card16 (fiber16 S p). -/
theorem cardZ4_4_eq_sum_fibers (S : Vec4 4 → Bool) :
    cardZ4_4 S = sum16 (fun p => card16 (fiber16 S p)) := by
  have hcard_f : cardZ4_4 S =
      (List.range 256).foldl (fun acc m => acc + if S (nat256ToVec4 m) then 1 else 0) 0 := by
    simp only [cardZ4_4]
    have hstep : (fun acc m => if S (nat256ToVec4 m) then acc + 1 else acc) =
                 (fun acc m => acc + if S (nat256ToVec4 m) then 1 else 0) := by
      funext acc m; cases S (nat256ToVec4 m) <;> simp
    rw [hstep]
  rw [hcard_f]
  have h256 : ∀ g : Nat → Nat,
      (List.range 256).foldl (fun acc m => acc + g m) 0 =
      sum16 (fun q => sum16 (fun p => g (16 * q.val + p.val))) := by
    intro g
    have hrange : ∀ (a b : Nat),
        (List.range (a + b)).foldl (fun acc m => acc + g m) 0 =
        (List.range a).foldl (fun acc m => acc + g m) 0 +
        (List.range b).foldl (fun acc m => acc + g (a + m)) 0 := by
      intro a b
      induction b with
      | zero => simp
      | succ b ih =>
        rw [← Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        omega
    have hblk : ∀ (k : Nat),
        (List.range (16 * k)).foldl (fun acc m => acc + g m) 0 =
        (List.range k).foldl (fun acc q => acc + sum16 (fun p => g (16 * q + p.val))) 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hm : 16 * (k + 1) = 16 * k + 16 := by omega
        rw [hm, hrange (16 * k) 16, ih, foldl_range16_eq_sum16 (fun m => g (16 * k + m)),
            List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show (256 : Nat) = 16 * 16 by rfl, hblk 16,
        foldl_range16_eq_sum16 (fun q => sum16 (fun p => g (16 * q + p.val)))]
  rw [h256 (fun m => if S (nat256ToVec4 m) then 1 else 0)]
  rw [sum16_swap]
  congr 1; funext p; simp only [card16]; congr 1; funext q
  have hmod : (16 * q.val + p.val) % 16 = p.val := by have := p.isLt; omega
  have hdiv : (16 * q.val + p.val) / 16 = q.val := by have := p.isLt; omega
  simp only [nat256ToVec4, fiber16, hmod, hdiv]
  rfl

/-- Translation of S in (Z/4Z)^4 preserves 4-AP-freeness and cardinality. -/
def shiftS (t : Vec4 4) (S : Vec4 4 → Bool) : Vec4 4 → Bool :=
  fun x => S (add4 x t)

private theorem add4_assoc {n : Nat} (a b c : Vec4 n) : add4 (add4 a b) c = add4 a (add4 b c) := by
  funext i; apply Fin.ext; simp only [add4]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem add4_comm {n : Nat} (a b : Vec4 n) : add4 a b = add4 b a := by
  funext i; apply Fin.ext; simp only [add4]; rw [Nat.add_comm]

private theorem shiftS_is4APFree (t : Vec4 4) (S : Vec4 4 → Bool) (hS : Is4APFree S) :
    Is4APFree (shiftS t S) := by
  intro a d hap ⟨h0, h1, h2, h3⟩
  let a' := add4 a t
  have hne : ∀ x y : Vec4 4, x ≠ y → add4 x t ≠ add4 y t := by
    intro x y hxy heq; apply hxy; funext i; apply Fin.ext
    have hi := congrArg Fin.val (congrFun heq i)
    simp only [add4] at hi
    have hx := (x i).isLt; have hy := (y i).isLt; have ht := (t i).isLt
    omega
  have hs : ∀ k, add4 a' (smul4 k d) = add4 (add4 a (smul4 k d)) t := fun k => by
    simp only [a']; rw [add4_assoc, add4_comm t, ← add4_assoc]
  have hs1 : add4 a' d = add4 (add4 a d) t := by
    simp only [a']; rw [add4_assoc, add4_comm t, ← add4_assoc]
  have hap' : Is4AP a' d :=
    ⟨by rw [hs1]; exact hne _ _ hap.1,
     by rw [hs 2]; exact hne _ _ hap.2.1,
     by rw [hs 3]; exact hne _ _ hap.2.2.1,
     by rw [hs1, hs 2]; exact hne _ _ hap.2.2.2.1,
     by rw [hs1, hs 3]; exact hne _ _ hap.2.2.2.2.1,
     by rw [hs 2, hs 3]; exact hne _ _ hap.2.2.2.2.2⟩
  apply hS a' d hap'
  exact ⟨h0, by rw [hs1]; exact h1, by rw [hs 2]; exact h2, by rw [hs 3]; exact h3⟩

/-- Bitwise helper for carry arithmetic in Z/4Z: instant 8-case check! -/
private theorem bit_add_mod4 (bp bp0 bq : Bool) :
    ((if bp then 1 else 0) + 2 * (if bq then 1 else 0) + ((if bp0 then 1 else 0) + 2 * 0)) % 4 =
    (if xor bp bp0 then 1 else 0) + 2 * (if xor bq (bp && bp0) then 1 else 0) := by
  cases bp <;> cases bp0 <;> cases bq <;> rfl

/-- Shifting by pack4 p0 0 permutes parity fibers by XOR p0 and preserves each fiber's size! -/
private theorem shift_parity_card (p0 : Fin 16) (S : Vec4 4 → Bool) :
    let t := pack4 (nat4ToVec2 p0.val) (fun _ => false)
    card16 (fiber16 (shiftS t S) ⟨0, by decide⟩) = card16 (fiber16 S p0) ∧
    cardZ4_4 (shiftS t S) = cardZ4_4 S := by
  intro t
  have hfib_card : ∀ p : Fin 16, card16 (fiber16 (shiftS t S) p) = card16 (fiber16 S (xor16 p p0)) := by
    intro p
    let carry : Fin 16 := ⟨p.val &&& p0.val, by
      have : ∀ a b : Fin 16, a.val &&& b.val < 16 := by decide
      exact this p p0⟩
    have hbit_xor : ∀ (a b : Fin 16) (i : Fin 4),
        (((a.val ^^^ b.val) >>> i.val) &&& 1 == 1) =
        xor ((a.val >>> i.val) &&& 1 == 1) ((b.val >>> i.val) &&& 1 == 1) := by decide
    have hbit_and : ∀ (a b : Fin 16) (i : Fin 4),
        (((a.val &&& b.val) >>> i.val) &&& 1 == 1) =
        (((a.val >>> i.val) &&& 1 == 1) && ((b.val >>> i.val) &&& 1 == 1)) := by decide
    have hpt : ∀ q : Fin 16,
        fiber16 (shiftS t S) p q = fiber16 S (xor16 p p0) (xor16 q carry) := by
      intro q
      simp only [fiber16, shiftS, t]
      congr 1
      funext i; apply Fin.ext
      simp only [add4, pack4, xor16]
      simp only [nat4ToVec2, Bool.false_eq_true, ↓reduceIte]
      simp only [hbit_xor p p0 i, hbit_xor q carry i]
      simp only [carry, hbit_and p p0 i]
      exact bit_add_mod4 ((p.val >>> i.val) &&& 1 == 1) ((p0.val >>> i.val) &&& 1 == 1)
                         ((q.val >>> i.val) &&& 1 == 1)
    have hfun : (fun q : Fin 16 => if fiber16 (shiftS t S) p q then 1 else 0) =
                (fun q : Fin 16 => if fiber16 S (xor16 p p0) (xor16 q carry) then 1 else 0) := by
      funext q; rw [hpt q]
    change sum16 (fun q => if fiber16 (shiftS t S) p q then 1 else 0) =
           sum16 (fun q => if fiber16 S (xor16 p p0) q then 1 else 0)
    rw [hfun]
    exact sum16_bijection (fun q => xor16 q carry) (fun q => xor16 q carry)
      (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
      (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
      (fun q => if fiber16 S (xor16 p p0) q then 1 else 0)
  constructor
  · rw [hfib_card ⟨0, by decide⟩]
    change card16 (fiber16 S (xor16 0 p0)) = card16 (fiber16 S p0)
    rw [xor16_zero_left]
  · rw [cardZ4_4_eq_sum_fibers, cardZ4_4_eq_sum_fibers]
    have hfun : (fun p : Fin 16 => card16 (fiber16 (shiftS t S) p)) =
                (fun p : Fin 16 => card16 (fiber16 S (xor16 p p0))) := by
      funext p; exact hfib_card p
    rw [hfun]
    exact sum16_bijection (fun p => xor16 p p0) (fun p => xor16 p p0)
      (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
      (fun x => by rw [xor16_assoc, xor16_self, xor16_zero_right])
      (fun p => card16 (fiber16 S p))

/-! ### Part 2: Explicit GL(4, F_2) 2-Transitivity (29 verified matrices) -/

private def mat1 (u : Nat) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  match u with
  | 1 => (⟨14, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | 2 => (⟨1, by decide⟩, ⟨14, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | 3 => (⟨1, by decide⟩, ⟨15, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | 4 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨14, by decide⟩, ⟨4, by decide⟩)
  | 5 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨15, by decide⟩, ⟨4, by decide⟩)
  | 6 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨12, by decide⟩, ⟨4, by decide⟩)
  | 7 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨13, by decide⟩, ⟨4, by decide⟩)
  | 8 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨14, by decide⟩)
  | 9 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨15, by decide⟩)
  | 10 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩)
  | 11 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨13, by decide⟩)
  | 12 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩)
  | 13 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩)
  | 14 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩)
  | _ => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩)

private def mat2 (w : Nat) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  match w with
  | 1 => (⟨15, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩)
  | 2 => (⟨2, by decide⟩, ⟨15, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
  | 3 => (⟨2, by decide⟩, ⟨13, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩)
  | 4 => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨15, by decide⟩, ⟨5, by decide⟩)
  | 5 => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩)
  | 6 => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩)
  | 7 => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩, ⟨3, by decide⟩)
  | 8 => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨15, by decide⟩)
  | 9 => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩)
  | 10 => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩)
  | 11 => (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩)
  | 12 => (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩)
  | 13 => (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨9, by decide⟩)
  | _ => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩)

private def applyMat (m : Fin 16 × Fin 16 × Fin 16 × Fin 16) (x : Fin 16) : Fin 16 :=
  linMap16 m.1 m.2.1 m.2.2.1 m.2.2.2 x

private def isBasisMat (m : Fin 16 × Fin 16 × Fin 16 × Fin 16) : Bool :=
  isBasis16 m.1 m.2.1 m.2.2.1 m.2.2.2

private def invMat (m : Fin 16 × Fin 16 × Fin 16 × Fin 16) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  (linMapInv m.1 m.2.1 m.2.2.1 m.2.2.2 ⟨1, by decide⟩,
   linMapInv m.1 m.2.1 m.2.2.1 m.2.2.2 ⟨2, by decide⟩,
   linMapInv m.1 m.2.1 m.2.2.1 m.2.2.2 ⟨4, by decide⟩,
   linMapInv m.1 m.2.1 m.2.2.1 m.2.2.2 ⟨8, by decide⟩)

private def compMat (m2 m1 : Fin 16 × Fin 16 × Fin 16 × Fin 16) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  (applyMat m2 m1.1, applyMat m2 m1.2.1, applyMat m2 m1.2.2.1, applyMat m2 m1.2.2.2)

private theorem mat1_ok :
    ∀ u : Fin 16, u ≠ 0 → isBasisMat (mat1 u.val) = true ∧ applyMat (mat1 u.val) u = ⟨14, by decide⟩ := by
  decide

private theorem mat2_ok :
    ∀ w : Fin 16, w ≠ 0 → w ≠ ⟨14, by decide⟩ →
      isBasisMat (mat2 w.val) = true ∧
      applyMat (mat2 w.val) ⟨14, by decide⟩ = ⟨14, by decide⟩ ∧
      applyMat (mat2 w.val) w = ⟨15, by decide⟩ := by
  decide

private theorem applyMat_zero (m : Fin 16 × Fin 16 × Fin 16 × Fin 16) :
    applyMat m 0 = 0 := by
  change xor16 (xor16 0 0) (xor16 0 0) = 0; decide

private theorem applyMat_comp (B A : Fin 16 × Fin 16 × Fin 16 × Fin 16) (z : Fin 16) :
    applyMat (compMat B A) z = applyMat B (applyMat A z) := by
  have hBxor : ∀ x y : Fin 16, applyMat B (xor16 x y) = xor16 (applyMat B x) (applyMat B y) :=
    linMap16_xor B.1 B.2.1 B.2.2.1 B.2.2.2
  have hBif : ∀ (c : Fin 16) (b : Bool), applyMat B (if b then c else 0) = if b then applyMat B c else 0 := by
    intro c b; cases b <;> simp [applyMat_zero]
  have hA : applyMat A z =
      xor16 (xor16 (if (z.val &&& 1 == 1) then A.1 else 0)
                   (if ((z.val >>> 1) &&& 1 == 1) then A.2.1 else 0))
            (xor16 (if ((z.val >>> 2) &&& 1 == 1) then A.2.2.1 else 0)
                   (if ((z.val >>> 3) &&& 1 == 1) then A.2.2.2 else 0)) := rfl
  rw [hA, hBxor, hBxor, hBxor, hBif, hBif, hBif, hBif]
  rfl

/-- GL(4, F_2) 2-Transitivity: for any distinct nonzero u, w in F_2^4, there exists an explicit
    invertible linear map T sending 14 -> u and 15 -> w! -/
theorem gl4_two_transitive (u w : Fin 16) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w) :
    ∃ m : Fin 16 × Fin 16 × Fin 16 × Fin 16,
      isBasisMat m = true ∧
      applyMat m ⟨14, by decide⟩ = u ∧
      applyMat m ⟨15, by decide⟩ = w := by
  let m1 := mat1 u.val
  have h1 := mat1_ok u hu
  let w' := applyMat m1 w
  have hw'0 : w' ≠ 0 := by
    intro h0
    apply hw
    exact linMap16_inj_of_basis m1.1 m1.2.1 m1.2.2.1 m1.2.2.2 h1.1 w 0 (h0.trans (applyMat_zero m1).symm)
  have hw'14 : w' ≠ ⟨14, by decide⟩ := by
    intro h14
    apply huw
    exact linMap16_inj_of_basis m1.1 m1.2.1 m1.2.2.1 m1.2.2.2 h1.1 u w (h1.2.trans h14.symm)
  let m2 := mat2 w'.val
  have h2 := mat2_ok w' hw'0 hw'14
  let fwd := compMat m2 m1
  have hcomp_eval : ∀ x : Fin 16, applyMat fwd x = applyMat m2 (applyMat m1 x) :=
    applyMat_comp m2 m1
  have hfwd_basis : isBasisMat fwd = true := by
    rw [isBasisMat, isBasis16, List.all_eq_true]
    intro x _
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    by_cases hx0 : x.val = 0
    · left; exact hx0
    · right
      change applyMat fwd x ≠ 0
      rw [hcomp_eval]
      intro h0
      have hx1 : applyMat m1 x = 0 :=
        linMap16_inj_of_basis m2.1 m2.2.1 m2.2.2.1 m2.2.2.2 h2.1 _ _ (h0.trans (applyMat_zero m2).symm)
      have hxeq : x = 0 :=
        linMap16_inj_of_basis m1.1 m1.2.1 m1.2.2.1 m1.2.2.2 h1.1 _ _ (hx1.trans (applyMat_zero m1).symm)
      exact hx0 (congrArg Fin.val hxeq)
  let inv := invMat fwd
  let Tinv : Fin 16 → Fin 16 := linMapInv fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2
  have hTinv_xor : ∀ a b : Fin 16, Tinv (xor16 a b) = xor16 (Tinv a) (Tinv b) := by
    intro a b
    apply linMap16_inj_of_basis fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 hfwd_basis
    rw [linMap16_xor, linMapInv_right fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 hfwd_basis,
        linMapInv_right fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 hfwd_basis,
        linMapInv_right fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 hfwd_basis]
  have hTinv0 : Tinv 0 = 0 := by
    apply linMap16_inj_of_basis fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 hfwd_basis
    rw [linMapInv_right fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 hfwd_basis]
    exact (applyMat_zero fwd).symm
  have hinv_eval : ∀ y : Fin 16, applyMat inv y = Tinv y := by
    intro y
    have hbit : ∀ z : Fin 16,
        z = xor16 (xor16 (if (z.val &&& 1 == 1) then ⟨1, by decide⟩ else 0)
                         (if ((z.val >>> 1) &&& 1 == 1) then ⟨2, by decide⟩ else 0))
                  (xor16 (if ((z.val >>> 2) &&& 1 == 1) then ⟨4, by decide⟩ else 0)
                         (if ((z.val >>> 3) &&& 1 == 1) then ⟨8, by decide⟩ else 0)) := by decide
    have hif : ∀ (c : Fin 16) (b : Bool), Tinv (if b then c else 0) = if b then Tinv c else 0 := by
      intro c b; cases b <;> simp [hTinv0]
    have hrhs : Tinv y =
        xor16 (xor16 (if (y.val &&& 1 == 1) then Tinv ⟨1, by decide⟩ else 0)
                     (if ((y.val >>> 1) &&& 1 == 1) then Tinv ⟨2, by decide⟩ else 0))
              (xor16 (if ((y.val >>> 2) &&& 1 == 1) then Tinv ⟨4, by decide⟩ else 0)
                     (if ((y.val >>> 3) &&& 1 == 1) then Tinv ⟨8, by decide⟩ else 0)) := by
      conv => lhs; rw [hbit y]
      rw [hTinv_xor, hTinv_xor, hTinv_xor, hif, hif, hif, hif]
    exact hrhs.symm
  have hinv_basis : isBasisMat inv = true := by
    rw [isBasisMat, isBasis16, List.all_eq_true]
    intro x _
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    by_cases hx0 : x.val = 0
    · left; exact hx0
    · right
      change applyMat inv x ≠ 0
      rw [hinv_eval]
      intro h0
      have hx := congrArg (applyMat fwd) h0
      have hrf : applyMat fwd (Tinv x) = x := linMapInv_right fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 hfwd_basis x
      rw [hrf, applyMat_zero fwd] at hx
      exact hx0 (congrArg Fin.val hx)
  refine ⟨inv, hinv_basis, ?_, ?_⟩
  · rw [hinv_eval]
    have hfu : applyMat fwd u = ⟨14, by decide⟩ := by rw [hcomp_eval, h1.2, h2.2.1]
    rw [← hfu]; exact linMapInv_left fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 hfwd_basis u
  · rw [hinv_eval]
    have hfw : applyMat fwd w = ⟨15, by decide⟩ := by rw [hcomp_eval]; exact h2.2.2
    rw [← hfw]; exact linMapInv_left fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 hfwd_basis w

/-- Transpose (adjoint) of a linear map m on Fin 16: satisfies dot4 (adjMat m v) x = dot4 v (applyMat m x). -/
def adjMat (m : Fin 16 × Fin 16 × Fin 16 × Fin 16) (v : Fin 16) : Fin 16 :=
  let val :=
    (if dot4 v.val m.1.val then 1 else 0) +
    2 * (if dot4 v.val m.2.1.val then 1 else 0) +
    4 * (if dot4 v.val m.2.2.1.val then 1 else 0) +
    8 * (if dot4 v.val m.2.2.2.val then 1 else 0)
  ⟨val, by
    simp only [val]
    cases dot4 v.val m.1.val <;> cases dot4 v.val m.2.1.val <;>
    cases dot4 v.val m.2.2.1.val <;> cases dot4 v.val m.2.2.2.val <;> decide⟩

theorem dot4_adjMat (m : Fin 16 × Fin 16 × Fin 16 × Fin 16) (v x : Fin 16) :
    dot4 (adjMat m v).val x.val = dot4 v.val (applyMat m x).val := by
  have hdx : ∀ a b : Fin 16, dot4 v.val (xor16 a b).val = xor (dot4 v.val a.val) (dot4 v.val b.val) :=
    fun a b => dot4_xor_right v.val a.val b.val a.isLt b.isLt v.isLt
  simp only [applyMat, linMap16]
  rw [hdx, hdx, hdx]
  have h0 : dot4 v.val 0 = false := by
    have : ∀ w : Fin 16, dot4 w.val 0 = false := by decide
    exact this v
  have hif : ∀ (c : Fin 16) (b : Bool), dot4 v.val (if b then c else (0 : Fin 16)).val = (b && dot4 v.val c.val) := by
    intro c b; cases b <;> simp [h0]
  rw [hif, hif, hif, hif]
  simp only [adjMat, dot4]
  have hdec : ∀ (b0 b1 b2 b3 : Bool) (xx : Fin 16),
      let val := (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0)
      let c := val &&& xx.val
      xor (xor (c &&& 1 == 1) ((c >>> 1) &&& 1 == 1)) (xor ((c >>> 2) &&& 1 == 1) ((c >>> 3) &&& 1 == 1)) =
      xor (xor ((xx.val &&& 1 == 1) && b0) (((xx.val >>> 1) &&& 1 == 1) && b1))
          (xor (((xx.val >>> 2) &&& 1 == 1) && b2) (((xx.val >>> 3) &&& 1 == 1) && b3)) := by
    decide
  exact hdec (dot4 v.val m.1.val) (dot4 v.val m.2.1.val) (dot4 v.val m.2.2.1.val) (dot4 v.val m.2.2.2.val) x

/-! ### Part 3: Pure-Kernel List-Based Forward-Checking DFS Refutation (Zero Bitmasks, Instant!) -/

/-- Precomputed list of valid half-cube normals v in 1..15 with dot4 v p = true. -/
def validList : Nat → List Nat
  | 1  => [1, 3, 5, 7, 9, 11, 13, 15]
  | 2  => [2, 3, 6, 7, 10, 11, 14, 15]
  | 3  => [1, 2, 5, 6, 9, 10, 13, 14]
  | 4  => [4, 5, 6, 7, 12, 13, 14, 15]
  | 5  => [1, 3, 4, 6, 9, 11, 12, 14]
  | 6  => [2, 3, 4, 5, 10, 11, 12, 13]
  | 7  => [1, 2, 4, 7, 9, 10, 12, 15]
  | 8  => [8, 9, 10, 11, 12, 13, 14, 15]
  | 9  => [1, 3, 5, 7, 8, 10, 12, 14]
  | 10 => [2, 3, 6, 7, 8, 9, 12, 13]
  | 11 => [1, 2, 5, 6, 8, 11, 12, 15]
  | 12 => [4, 5, 6, 7, 8, 9, 10, 11]
  | 13 => [1, 3, 4, 6, 8, 10, 13, 15]
  | 14 => [2, 3, 4, 5, 8, 9, 14, 15]
  | 15 => [1, 2, 4, 7, 8, 11, 13, 14]
  | _  => []

/-- Fast lookup-table dot4 on 0..15 (zero bitwise ops in kernel DFS!). -/
def dot4Fast (a b : Nat) : Bool :=
  (validList b).contains a

/-- Pairwise half-cube compatibility test using pure table lookup. -/
def compatPair (p1 v1 p2 v2 : Nat) : Bool :=
  let d := p1 ^^^ p2
  dot4Fast v1 d || dot4Fast v2 d

/-- Prune remaining domains for positions q..13 given (p, v1). -/
def pruneDomsList (p v1 q : Nat) : List (List Nat) → Option (List (List Nat))
  | [] => some []
  | dm :: rest =>
    let d := p ^^^ q
    let nm := if dot4Fast v1 d then dm else dm.filter (fun v2 => dot4Fast v2 d)
    if nm.isEmpty then none
    else
      match pruneDomsList p v1 (q + 1) rest with
      | none => none
      | some rest' => some (nm :: rest')

/-- Structurally recursive forward-checking DFS on fuel = doms.length. -/
def dfs13 : (fuel p : Nat) → List (List Nat) → Bool
  | 0, _, _ => true
  | _, _, [] => true
  | fuel + 1, p, dm :: rest =>
    dm.any fun v1 =>
      match pruneDomsList p v1 (p + 1) rest with
      | none => false
      | some rest' => dfs13 fuel (p + 1) rest'

def initDoms13 : List (List Nat) :=
  [validList 1, validList 2, validList 3, validList 4, validList 5,
   validList 6, validList 7, validList 8, validList 9, validList 10,
   validList 11, validList 12, validList 13]

/-- Pure-kernel 2,105-node check: NO 13 compatible half-cubes exist on {1..13}! -/
theorem dfs13_init_false : dfs13 13 1 initDoms13 = false := by
  decide

private theorem dot4Fast_eq_dot4 : ∀ a b : Fin 16, dot4Fast a.val b.val = dot4 a.val b.val := by
  decide

private theorem mem_validList_of_dot4 :
    ∀ p v : Fin 16, p ≠ 0 → dot4 v.val p.val = true → v.val ∈ validList p.val := by
  decide

private theorem pruneDomsList_sound (vf : Fin 16 → Fin 16)
    (hcomp : ∀ a b : Fin 16, a.val ≥ 1 → a.val ≤ 13 → b.val ≥ 1 → b.val ≤ 13 → a ≠ b →
      dot4 (vf a).val (a.val ^^^ b.val) = true ∨ dot4 (vf b).val (a.val ^^^ b.val) = true) :
    ∀ (p : Fin 16) (_hp1 : p.val ≥ 1) (_hp13 : p.val ≤ 13) (q : Nat) (doms : List (List Nat))
      (_hqp : q > p.val) (hqlen : q + doms.length ≤ 14),
      (∀ (i : Nat) (hi : i < doms.length),
        (vf ⟨q + i, by omega⟩).val ∈ doms[i]) →
      ∃ doms', pruneDomsList p.val (vf p).val q doms = some doms' ∧
        ∃ (_hrl : doms'.length = doms.length),
          (∀ (i : Nat) (hi : i < doms'.length),
            (vf ⟨q + i, by omega⟩).val ∈ doms'[i]) := by
  intro p hp1 hp13 q doms
  induction doms generalizing q with
  | nil =>
    intro _ _ _
    exact ⟨[], rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons dm rest ih =>
    intro hqp hlen hmem
    simp only [List.length_cons] at hlen
    have hq_lt : q < 16 := by omega
    let qf : Fin 16 := ⟨q, hq_lt⟩
    have hpq_ne : p ≠ qf := by intro h; have hv := congrArg Fin.val h; dsimp [qf] at hv; omega
    have hdm_mem : (vf qf).val ∈ dm := by
      have hm := hmem 0 (by simp)
      have hidx : (⟨q + 0, by omega⟩ : Fin 16) = qf := Fin.ext (by dsimp [qf])
      rw [hidx] at hm; exact hm
    have hc := hcomp p qf hp1 hp13 (by dsimp [qf]; omega) (by dsimp [qf]; omega) hpq_ne
    let d : Fin 16 := xor16 p qf
    have hd_val : d.val = p.val ^^^ q := rfl
    let nm := if dot4Fast (vf p).val (p.val ^^^ q) then dm else dm.filter (fun v2 => dot4Fast v2 (p.val ^^^ q))
    have hnm_mem : (vf qf).val ∈ nm := by
      simp only [nm]
      rw [← hd_val, dot4Fast_eq_dot4 (vf p) d]
      cases h1 : dot4 (vf p).val d.val
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter]
        refine ⟨hdm_mem, ?_⟩
        rw [dot4Fast_eq_dot4 (vf qf) d]
        rcases hc with hpa | hqb
        · rw [hd_val] at h1; rw [hpa] at h1; contradiction
        · exact hqb
      · simp only [↓reduceIte]; exact hdm_mem
    have hnm_ne : nm.isEmpty = false := by
      cases hnm : nm with
      | nil => rw [hnm] at hnm_mem; cases hnm_mem
      | cons _ _ => rfl
    have ih_res := ih (q + 1) (by omega) (by omega) (fun i hi => by
      have hm := hmem (i + 1) (by simp; omega)
      have hidx : (⟨q + (i + 1), by omega⟩ : Fin 16) = ⟨q + 1 + i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hidx]; exact hm)
    rcases ih_res with ⟨rest', hpr, hrl, hrm⟩
    refine ⟨nm :: rest', ?_, by simp [hrl], ?_⟩
    · simp only [pruneDomsList]; change (if nm.isEmpty then none else match pruneDomsList p.val (vf p).val (q + 1) rest with | none => none | some rest' => some (nm :: rest')) = some (nm :: rest')
      rw [hnm_ne, hpr]; rfl
    · intro i hi
      cases i with
      | zero =>
        have hidx : (⟨q + 0, by omega⟩ : Fin 16) = qf := Fin.ext (by dsimp [qf])
        rw [hidx]; exact hnm_mem
      | succ i' =>
        have hi' : i' < rest'.length := by simp at hi; omega
        have hm := hrm i' hi'
        have hidx : (⟨q + (i' + 1), by omega⟩ : Fin 16) = ⟨q + 1 + i', by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hm

private theorem dfs13_sound (vf : Fin 16 → Fin 16)
    (hcomp : ∀ a b : Fin 16, a.val ≥ 1 → a.val ≤ 13 → b.val ≥ 1 → b.val ≤ 13 → a ≠ b →
      dot4 (vf a).val (a.val ^^^ b.val) = true ∨ dot4 (vf b).val (a.val ^^^ b.val) = true) :
    ∀ (fuel : Nat) (doms : List (List Nat)) (p : Nat)
      (_hfl : fuel = doms.length) (_hp1 : p ≥ 1) (hplen : p + doms.length = 14),
      (∀ (i : Nat) (hi : i < doms.length),
        (vf ⟨p + i, by omega⟩).val ∈ doms[i]) →
      dfs13 fuel p doms = true := by
  intro fuel
  induction fuel with
  | zero => intro doms p _ _ _ _; rfl
  | succ f ih =>
    intro doms p hfl hp1 hlen hmem
    cases doms with
    | nil => simp at hfl
    | cons dm rest =>
      simp only [List.length_cons] at hfl hlen
      have hp_lt : p < 16 := by omega
      let pf : Fin 16 := ⟨p, hp_lt⟩
      have hdm_mem : (vf pf).val ∈ dm := by
        have hm := hmem 0 (by simp)
        have hidx : (⟨p + 0, by omega⟩ : Fin 16) = pf := Fin.ext (by dsimp [pf])
        rw [hidx] at hm; exact hm
      have hpr := pruneDomsList_sound vf hcomp pf (by dsimp [pf]; omega) (by dsimp [pf]; omega)
        (p + 1) rest (by dsimp [pf]; omega) (by omega)
        (fun i hi => by
          have hm := hmem (i + 1) (by simp; omega)
          have hidx : (⟨p + (i + 1), by omega⟩ : Fin 16) = ⟨p + 1 + i, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hidx]; exact hm)
      rcases hpr with ⟨rest', hpr_eq, hrl, hrm⟩
      have hnext : dfs13 f (p + 1) rest' = true := ih rest' (p + 1) (by omega) (by omega) (by omega) hrm
      simp only [dfs13, List.any_eq_true]
      refine ⟨(vf pf).val, hdm_mem, ?_⟩
      change (match pruneDomsList pf.val (vf pf).val (p + 1) rest with | none => false | some rest' => dfs13 f (p + 1) rest') = true
      rw [hpr_eq]
      exact hnext

/-- PURE-KERNEL REFUTATION: No 13 pairwise compatible half-cubes exist on {1..13} with <v_p, p> = 1! -/
theorem no_13_halfcubes_on_1_to_13 (vf : Fin 16 → Fin 16)
    (hdiag : ∀ p : Fin 16, p.val ≥ 1 → p.val ≤ 13 → dot4 (vf p).val p.val = true)
    (hcomp : ∀ a b : Fin 16, a.val ≥ 1 → a.val ≤ 13 → b.val ≥ 1 → b.val ≤ 13 → a ≠ b →
      dot4 (vf a).val (a.val ^^^ b.val) = true ∨ dot4 (vf b).val (a.val ^^^ b.val) = true) :
    False := by
  have hlen : initDoms13.length = 13 := rfl
  have hinit : ∀ (i : Nat) (hi : i < initDoms13.length),
      (vf ⟨1 + i, by rw [hlen] at hi; omega⟩).val ∈ initDoms13[i] := by
    intro i hi
    have hdi : initDoms13[i] = validList (1 + i) := by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
      | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl
      | k + 13, h => exfalso; rw [hlen] at h; omega
    rw [hdi]
    have hi13 : i < 13 := by rw [hlen] at hi; exact hi
    let q : Fin 16 := ⟨1 + i, by omega⟩
    have hqne0 : q ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [q] at this; omega
    exact mem_validList_of_dot4 q (vf q) hqne0 (hdiag q (by dsimp [q]; omega) (by dsimp [q]; omega))
  have ht := dfs13_sound vf hcomp 13 initDoms13 1 rfl (by omega) rfl hinit
  rw [dfs13_init_false] at ht
  exact Bool.noConfusion ht

/-! ### Part 4: Master Theorem alpha_4((Z/4Z)^4) = 128 -/

/-- Decidable check whether fiber A avoids difference d. -/
def avoids16Bool (A : Fin 16 → Bool) (d : Fin 16) : Bool :=
  (List.finRange 16).all fun q => !(A q && A (xor16 q d))

private theorem avoids16Bool_iff (A : Fin 16 → Bool) (d : Fin 16) :
    avoids16Bool A d = true ↔ Avoids16 A d := by
  simp only [avoids16Bool, Avoids16, List.all_eq_true]
  constructor
  · intro h q ⟨h1, h2⟩
    have hq := h q (List.mem_finRange q)
    rw [h1, h2] at hq; contradiction
  · intro h q _
    cases h1 : A q <;> cases h2 : A (xor16 q d)
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨h1, h2⟩ (h q)

private def avoidedDiffs (A : Fin 16 → Bool) : Fin 16 → Bool :=
  fun d => d.val != 0 && avoids16Bool A d

/-- Constructive extraction of the half-cube normal vector for a fiber with card >= 6. -/
private def findNormal16Of (B : Fin 16 → Bool) : Fin 16 :=
  match (List.finRange 16).find? (fun v => v.val != 0 && (List.finRange 16).all (fun d => !B d || dot4 v.val d.val)) with
  | some v => v
  | none => ⟨1, by decide⟩

private def findNormal16 (A : Fin 16 → Bool) : Fin 16 :=
  findNormal16Of (avoidedDiffs A)

private theorem findNormal16_spec (A : Fin 16 → Bool) (hcard : card16 A ≥ 6) :
    ∀ d : Fin 16, d ≠ 0 → Avoids16 A d → dot4 (findNormal16 A).val d.val = true := by
  let B := avoidedDiffs A
  have hB0 : B 0 = false := rfl
  have hav : ∀ d : Fin 16, B d = true → Avoids16 A d := by
    intro d hd; simp only [B, avoidedDiffs, Bool.and_eq_true] at hd
    exact (avoids16Bool_iff A d).mp hd.2
  have hex := f2_4_card_ge_6_halfcube_dom A B hB0 hcard hav
  intro d hd_ne hav_d
  have hBd : B d = true := by
    simp only [B, avoidedDiffs, Bool.and_eq_true, bne_iff_ne]
    exact ⟨fun h => hd_ne (Fin.ext h), (avoids16Bool_iff A d).mpr hav_d⟩
  simp only [findNormal16, findNormal16Of]
  cases hf : (List.finRange 16).find? (fun v => v.val != 0 && (List.finRange 16).all (fun x => !B x || dot4 v.val x.val)) with
  | some v =>
    dsimp only
    have hv := List.find?_some hf
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv
    rcases hv.2 d (List.mem_finRange d) with hBf | hdot
    · rw [hBd] at hBf; contradiction
    · exact hdot
  | none =>
    exfalso
    rcases hex with ⟨v, hvne, hvd⟩
    have hnone := List.find?_eq_none.mp hf v (List.mem_finRange v)
    have hpred : (v.val != 0 && (List.finRange 16).all (fun x => !B x || dot4 v.val x.val)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨fun h => hvne (Fin.ext h), fun x _ => ?_⟩
      cases hBx : B x
      · left; rfl
      · right; exact hvd x hBx
    rw [hpred] at hnone; contradiction

/-- Helper: if at least 3 distinct nonzero fibers have card <= 5, and fiber 0 <= 16, rest <= 8,
    then sum16 <= 127! -/
private theorem sum16_le_127_of_three_light (f : Fin 16 → Nat)
    (hf0 : f 0 ≤ 16) (hfnz : ∀ p : Fin 16, p ≠ 0 → f p ≤ 8)
    (a b c : Fin 16) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfa : f a ≤ 5) (hfb : f b ≤ 5) (hfc : f c ≤ 5) :
    sum16 f ≤ 127 := by
  let g : Fin 16 → Nat := fun p =>
    if p = 0 then 16
    else if p = a ∨ p = b ∨ p = c then 5
    else 8
  have hle : ∀ p : Fin 16, f p ≤ g p := by
    intro p; simp only [g]
    by_cases hp0 : p = 0
    · subst hp0; simp [hf0]
    · simp only [hp0, ↓reduceIte]
      by_cases hlight : p = a ∨ p = b ∨ p = c
      · simp only [hlight, ↓reduceIte]
        rcases hlight with rfl | rfl | rfl <;> assumption
      · simp only [hlight, ↓reduceIte]; exact hfnz p hp0
  have hsum_le := sum16_le f g hle
  have hg_eq : ∀ p : Fin 16,
      g p + (if p = a then 3 else 0) + (if p = b then 3 else 0) + (if p = c then 3 else 0) =
      (if p = 0 then 16 else 8) := by
    intro p; simp only [g]
    by_cases hp0 : p = 0
    · subst hp0; simp [ha0.symm, hb0.symm, hc0.symm]
    · simp only [hp0, ↓reduceIte]
      by_cases hpa : p = a
      · subst hpa; simp [hab, hac]
      · by_cases hpb : p = b
        · subst hpb; simp [hpa, hbc]
        · by_cases hpc : p = c
          · subst hpc; simp [hpa, hpb]
          · simp [hpa, hpb, hpc]
  have hpt3 : ∀ x0 : Fin 16, sum16 (fun p => if p = x0 then 3 else 0) = 3 :=
    fun x0 => sum16_point x0 (fun _ => 3)
  have hbase : sum16 (fun p : Fin 16 => if p = 0 then 16 else 8) = 136 := by decide
  have htot : sum16 g + 3 + 3 + 3 = 136 := by
    calc sum16 g + 3 + 3 + 3
        = sum16 g + sum16 (fun p => if p = a then 3 else 0) +
          sum16 (fun p => if p = b then 3 else 0) +
          sum16 (fun p => if p = c then 3 else 0) := by rw [hpt3 a, hpt3 b, hpt3 c]
      _ = sum16 (fun p => g p + (if p = a then 3 else 0) +
            (if p = b then 3 else 0) + (if p = c then 3 else 0)) := by
          rw [sum16_add, sum16_add, sum16_add]
      _ = sum16 (fun p : Fin 16 => if p = 0 then 16 else 8) := by
          congr 1; exact funext hg_eq
      _ = 136 := hbase
  omega

/-- MASTER THEOREM 2 (UPPER BOUND): Every 4-AP-free subset of (Z/4Z)^4 has cardinality <= 128! -/
theorem alpha4_Z4_4_le_128 (S : Vec4 4 → Bool) (hfree : Is4APFree S) :
    cardZ4_4 S ≤ 128 := by
  by_cases hall8 : ∀ p : Fin 16, card16 (fiber16 S p) ≤ 8
  · rw [cardZ4_4_eq_sum_fibers]
    have h1 := sum16_le (fun p => card16 (fiber16 S p)) (fun _ => 8) hall8
    rw [sum16_const] at h1; omega
  · have hex9 : ∃ p0 : Fin 16, card16 (fiber16 S p0) ≥ 9 := by
      match hf : (List.finRange 16).find? (fun p => card16 (fiber16 S p) >= 9) with
      | some p0 =>
        have hp := List.find?_some hf; exact ⟨p0, decide_eq_true_eq.mp hp⟩
      | none =>
        exfalso; apply hall8; intro p
        have hnone := List.find?_eq_none.mp hf p (List.mem_finRange p)
        by_cases hle : card16 (fiber16 S p) ≤ 8
        · exact hle
        · have hge : card16 (fiber16 S p) ≥ 9 := by omega
          simp [hge] at hnone
    rcases hex9 with ⟨p0, hp0⟩
    let t := pack4 (nat4ToVec2 p0.val) (fun _ => false)
    let S' := shiftS t S
    have hfree' : Is4APFree S' := shiftS_is4APFree t S hfree
    have hshift := shift_parity_card p0 S
    have hf0_ge9 : card16 (fiber16 S' 0) ≥ 9 := by
      have h1 : card16 (fiber16 S' 0) = card16 (fiber16 S p0) := hshift.1
      rw [h1]; exact hp0
    have hcard_eq : cardZ4_4 S' = cardZ4_4 S := hshift.2
    rw [← hcard_eq]
    have hf0_no_avoid : ∀ d : Fin 16, d ≠ 0 → ¬ Avoids16 (fiber16 S' 0) d := by
      intro d hd hav
      have hle := avoids_nonzero_card_le_8 (fiber16 S' 0) d hd hav
      omega
    have hfib_compat : ∀ p1 p2 : Fin 16, p1 ≠ p2 →
        Avoids16 (fiber16 S' p1) (xor16 p1 p2) ∨ Avoids16 (fiber16 S' p2) (xor16 p1 p2) := by
      intro p1 p2 hne
      by_cases h1 : avoids16Bool (fiber16 S' p1) (xor16 p1 p2) = true
      · left; exact (avoids16Bool_iff _ _).mp h1
      · right
        by_cases h2 : avoids16Bool (fiber16 S' p2) (xor16 p1 p2) = true
        · exact (avoids16Bool_iff _ _).mp h2
        · exfalso
          have hex_q : ∀ (A : Fin 16 → Bool) (d : Fin 16), avoids16Bool A d = false →
              ∃ q : Fin 16, A q = true ∧ A (xor16 q d) = true := by
            intro A d hf
            match hfq : (List.finRange 16).find? (fun q => A q && A (xor16 q d)) with
            | some q =>
              have hqp := List.find?_some hfq
              simp only [Bool.and_eq_true] at hqp; exact ⟨q, hqp⟩
            | none =>
              exfalso
              have hall : avoids16Bool A d = true := by
                rw [avoids16Bool, List.all_eq_true]
                intro q _
                have hnone := List.find?_eq_none.mp hfq q (List.mem_finRange q)
                cases ha : A q <;> cases hb : A (xor16 q d) <;> simp_all
              rw [hall] at hf; contradiction
          rcases hex_q _ _ (Bool.eq_false_iff.mpr h1) with ⟨q1, hq1a, hq1b⟩
          rcases hex_q _ _ (Bool.eq_false_iff.mpr h2) with ⟨q2, hq2a, hq2b⟩
          have hne_v : nat4ToVec2 p1.val ≠ nat4ToVec2 p2.val := fun heq => by
            apply hne; apply Fin.ext
            have := congrArg vec2ToNat4 heq
            rw [vec2ToNat4_nat4ToVec2 _ p1.isLt, vec2ToNat4_nat4ToVec2 _ p2.isLt] at this
            exact this
          have hxor_v : ∀ a b : Fin 16, xor2 (nat4ToVec2 a.val) (nat4ToVec2 b.val) = nat4ToVec2 (xor16 a b).val := by
            intro a b
            have := vec2ToNat4_xor (nat4ToVec2 a.val) (nat4ToVec2 b.val)
            rw [vec2ToNat4_nat4ToVec2 _ a.isLt, vec2ToNat4_nat4ToVec2 _ b.isLt] at this
            rw [← nat4ToVec2_vec2ToNat4 (xor2 _ _), this]; rfl
          apply (is4APFree_iff_fiber_diff S').mp hfree' (nat4ToVec2 p1.val) (nat4ToVec2 p2.val) hne_v
          refine ⟨⟨nat4ToVec2 q1.val, hq1a, ?_⟩, ⟨nat4ToVec2 q2.val, hq2a, ?_⟩⟩
          · rw [hxor_v p1 p2, hxor_v q1 (xor16 p1 p2)]; exact hq1b
          · rw [hxor_v p1 p2, hxor_v q2 (xor16 p1 p2)]; exact hq2b
    have hnz_av : ∀ p : Fin 16, p ≠ 0 → Avoids16 (fiber16 S' p) p := by
      intro p hp
      rcases hfib_compat 0 p hp.symm with h0av | hpav
      · exfalso
        rw [xor16_zero_left] at h0av; exact hf0_no_avoid p hp h0av
      · rw [xor16_zero_left] at hpav; exact hpav
    have hnz_le8 : ∀ p : Fin 16, p ≠ 0 → card16 (fiber16 S' p) ≤ 8 := fun p hp =>
      avoids_nonzero_card_le_8 _ p hp (hnz_av p hp)
    have hf0_le16 : card16 (fiber16 S' 0) ≤ 16 := by
      have h1 := sum16_le (fun q => if fiber16 S' 0 q then 1 else 0) (fun _ => 1)
        (fun q => by cases fiber16 S' 0 q <;> decide)
      rw [sum16_const] at h1; exact h1
    let lights : List (Fin 16) := (List.finRange 16).filter (fun p => p.val != 0 && card16 (fiber16 S' p) <= 5)
    have hlights_nd : lights.Nodup := List.Pairwise.filter _ (List.nodup_finRange 16)
    by_cases h3 : lights.length ≥ 3
    · match hl : lights, h3, hlights_nd with
      | a :: b :: c :: _, _, hnd' =>
        have hmem_a : a ∈ lights := by rw [hl]; simp
        have hmem_b : b ∈ lights := by rw [hl]; simp
        have hmem_c : c ∈ lights := by rw [hl]; simp
        have hpa := (List.mem_filter.mp hmem_a).2
        have hpb := (List.mem_filter.mp hmem_b).2
        have hpc := (List.mem_filter.mp hmem_c).2
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpa hpb hpc
        have hne_ab : a ≠ b := by
          rw [List.nodup_cons] at hnd'; exact fun h => hnd'.1 (by simp [h])
        have hne_ac : a ≠ c := by
          rw [List.nodup_cons] at hnd'; exact fun h => hnd'.1 (by simp [h])
        have hne_bc : b ≠ c := by
          rw [List.nodup_cons, List.nodup_cons] at hnd'; exact fun h => hnd'.2.1 (by simp [h])
        rw [cardZ4_4_eq_sum_fibers]
        have h127 := sum16_le_127_of_three_light (fun p => card16 (fiber16 S' p))
          hf0_le16 hnz_le8 a b c
          (fun h => hpa.1 (congrArg Fin.val h))
          (fun h => hpb.1 (congrArg Fin.val h))
          (fun h => hpc.1 (congrArg Fin.val h))
          hne_ab hne_ac hne_bc hpa.2 hpb.2 hpc.2
        omega
    · exfalso
      have hex_uw : ∃ u w : Fin 16, u ≠ 0 ∧ w ≠ 0 ∧ u ≠ w ∧
          ∀ p : Fin 16, p ≠ 0 → p ≠ u → p ≠ w → card16 (fiber16 S' p) ≥ 6 := by
        have hnot_in : ∀ p : Fin 16, p ≠ 0 → p ∉ lights → card16 (fiber16 S' p) ≥ 6 := by
          intro p hp hni
          by_cases hle5 : card16 (fiber16 S' p) ≤ 5
          · exfalso; apply hni
            rw [List.mem_filter]
            refine ⟨List.mem_finRange p, ?_⟩
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨fun h => hp (Fin.ext h), hle5⟩
          · omega
        match hl : lights, h3, hlights_nd with
        | [], _, _ =>
          exact ⟨⟨14, by decide⟩, ⟨15, by decide⟩, by decide, by decide, by decide,
            fun p hp _ _ => hnot_in p hp (by simp)⟩
        | [a], _, _ =>
          have hpa := (List.mem_filter.mp (by rw [hl]; simp : a ∈ lights)).2
          simp only [Bool.and_eq_true, bne_iff_ne] at hpa
          have ha0 : a ≠ 0 := fun h => hpa.1 (congrArg Fin.val h)
          let b : Fin 16 := if a = ⟨1, by decide⟩ then ⟨2, by decide⟩ else ⟨1, by decide⟩
          have hb0 : b ≠ 0 := by simp only [b]; split <;> decide
          have hab : a ≠ b := by simp only [b]; split <;> rename_i h <;> (intro heq; simp_all)
          exact ⟨a, b, ha0, hb0, hab, fun p hp hpa' _ => hnot_in p hp (by simp [hpa'])⟩
        | [a, b], _, hnd' =>
          rw [List.nodup_cons] at hnd'
          have hab : a ≠ b := fun h => hnd'.1 (by simp [h])
          have hpa := (List.mem_filter.mp (by rw [hl]; simp : a ∈ lights)).2
          have hpb := (List.mem_filter.mp (by rw [hl]; simp : b ∈ lights)).2
          simp only [Bool.and_eq_true, bne_iff_ne] at hpa hpb
          exact ⟨a, b, fun h => hpa.1 (congrArg Fin.val h), fun h => hpb.1 (congrArg Fin.val h), hab,
            fun p hp hpa' hpb' => hnot_in p hp (by simp [hpa', hpb'])⟩
        | _ :: _ :: _ :: _, hlt, _ => simp at hlt
      rcases hex_uw with ⟨u, w, hu, hw, huw, hheavy⟩
      rcases gl4_two_transitive u w hu hw huw with ⟨m, hm_basis, hm14, hm15⟩
      let vf : Fin 16 → Fin 16 := fun q => adjMat m (findNormal16 (fiber16 S' (applyMat m q)))
      have hTq_ok : ∀ q : Fin 16, q.val ≥ 1 → q.val ≤ 13 →
          applyMat m q ≠ 0 ∧ applyMat m q ≠ u ∧ applyMat m q ≠ w := by
        intro q hq1 hq13
        have hinj := linMap16_inj_of_basis m.1 m.2.1 m.2.2.1 m.2.2.2 hm_basis
        refine ⟨fun h => by have hv := congrArg Fin.val (hinj _ _ (h.trans (applyMat_zero m).symm)); simp at hv; omega,
                fun h => by have hv := congrArg Fin.val (hinj _ _ (h.trans hm14.symm)); dsimp at hv; omega,
                fun h => by have hv := congrArg Fin.val (hinj _ _ (h.trans hm15.symm)); dsimp at hv; omega⟩
      apply no_13_halfcubes_on_1_to_13 vf
      · intro q hq1 hq13
        have hok := hTq_ok q hq1 hq13
        simp only [vf]; rw [dot4_adjMat]
        exact findNormal16_spec (fiber16 S' (applyMat m q)) (hheavy _ hok.1 hok.2.1 hok.2.2)
          (applyMat m q) hok.1 (hnz_av _ hok.1)
      · intro a b ha1 ha13 hb1 hb13 hne
        have hoka := hTq_ok a ha1 ha13
        have hokb := hTq_ok b hb1 hb13
        have hinj := linMap16_inj_of_basis m.1 m.2.1 m.2.2.1 m.2.2.2 hm_basis
        have hne_T : applyMat m a ≠ applyMat m b := fun h => hne (hinj a b h)
        have hxor_T : applyMat m (xor16 a b) = xor16 (applyMat m a) (applyMat m b) :=
          linMap16_xor m.1 m.2.1 m.2.2.1 m.2.2.2 a b
        have hxor_nz : xor16 (applyMat m a) (applyMat m b) ≠ 0 := by
          intro h0; apply hne_T
          have : ∀ x y : Fin 16, xor16 x y = 0 → x = y := by decide
          exact this _ _ h0
        change dot4 (vf a).val (xor16 a b).val = true ∨ dot4 (vf b).val (xor16 a b).val = true
        simp only [vf]; rw [dot4_adjMat, dot4_adjMat, hxor_T]
        rcases hfib_compat (applyMat m a) (applyMat m b) hne_T with ha_av | hb_av
        · left
          exact findNormal16_spec _ (hheavy _ hoka.1 hoka.2.1 hoka.2.2) _ hxor_nz ha_av
        · right
          exact findNormal16_spec _ (hheavy _ hokb.1 hokb.2.1 hokb.2.2) _ hxor_nz hb_av

/-- COMPLETE EXACT CLOSURE OF alpha_4((Z/4Z)^4) = 128 (BOTH LOWER AND UPPER BOUNDS IN LEAN 4!):
    1. S128 is a 4-AP-free subset of (Z/4Z)^4 with |S128| = 128;
    2. Every 4-AP-free subset S of (Z/4Z)^4 satisfies |S| <= 128. -/
theorem alpha4_Z4_4_exact_128 :
    (Is4APFree S128 ∧ cardZ4_4 S128 = 128) ∧
    (∀ S : Vec4 4 → Bool, Is4APFree S → cardZ4_4 S ≤ 128) :=
  ⟨⟨S128_is4APFree, S128_card_eq_128⟩, alpha4_Z4_4_le_128⟩

end Z4Cap128
