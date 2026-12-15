/-
  Z4Cap128.HadamardCollapse
  Universal Hadamard-Rank Half-Cube Collapse for ALL n >= 1:
    Any m pairwise 4-AP-compatible half-cube fibers in (Z/4Z)^n satisfy m <= (n + 1)^2.
    Consequently, for every n >= 6, NO 2^n-half-cube (half-density) set exists in (Z/4Z)^n.
  Pure zero-Mathlib F_2 linear algebra (injective factorization Phi : F_2^m -> F_2^r),
  ZERO Classical.choice!
-/
import Z4Cap128.FiberChar

namespace Z4Cap128

/-- F_2 dot product of Boolean vectors of length n. -/
def xorFold : (r : Nat) → (Fin r → Bool) → Bool
  | 0, _ => false
  | r + 1, f => xor (xorFold r (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨r, Nat.lt_succ_self r⟩)

def dot2 {n : Nat} (u v : Vec2 n) : Bool :=
  xorFold n (fun i => u i && v i)

private theorem xorFold_false (r : Nat) : xorFold r (fun _ => false) = false := by
  induction r with
  | zero => rfl
  | succ r ih => simp [xorFold, ih]

private theorem xorFold_and_left (r : Nat) (c : Bool) (f : Fin r → Bool) :
    xorFold r (fun k => c && f k) = (c && xorFold r f) := by
  induction r with
  | zero => simp [xorFold]
  | succ r ih =>
    simp only [xorFold, ih]
    cases c <;> simp

private theorem xorFold_and_right (r : Nat) (f : Fin r → Bool) (c : Bool) :
    xorFold r (fun k => f k && c) = (xorFold r f && c) := by
  induction r with
  | zero => simp [xorFold]
  | succ r ih =>
    simp only [xorFold, ih]
    cases c <;> simp

private theorem xorFold_xor (r : Nat) (f g : Fin r → Bool) :
    xorFold r (fun k => xor (f k) (g k)) = xor (xorFold r f) (xorFold r g) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [xorFold, ih]
    cases xorFold r (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
    cases xorFold r (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
    cases f ⟨r, Nat.lt_succ_self r⟩ <;>
    cases g ⟨r, Nat.lt_succ_self r⟩ <;> rfl

private theorem xorFold_comm (r m : Nat) (h : Fin r → Fin m → Bool) :
    xorFold r (fun k => xorFold m (fun j => h k j)) =
    xorFold m (fun j => xorFold r (fun k => h k j)) := by
  induction r with
  | zero => simp [xorFold, xorFold_false]
  | succ r ih =>
    simp only [xorFold, ih, xorFold_xor]

private theorem xorFold_delta (m : Nat) (i : Fin m) (x : Fin m → Bool) :
    xorFold m (fun j => decide (i = j) && x j) = x i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [xorFold]
    by_cases hi : i.val = m
    · have hi' : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
      subst hi'
      have hzero : xorFold m (fun j : Fin m => decide ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) && x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = false := by
        have : (fun j : Fin m => decide ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) && x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = (fun _ => false) := by
          funext j
          have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
            intro heq
            have hv : m = j.val := congrArg Fin.val heq
            have hj := j.isLt
            omega
          simp [hne]
        rw [this, xorFold_false]
      rw [hzero]; simp
    · have hlt : i.val < m := by omega
      have hne : i ≠ ⟨m, Nat.lt_succ_self m⟩ := by intro heq; exact hi (congrArg Fin.val heq)
      have hsub : (fun j : Fin m => decide (i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) && x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                  (fun j : Fin m => decide ((⟨i.val, hlt⟩ : Fin m) = j) && x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
        funext j
        have heq : (i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ↔ ((⟨i.val, hlt⟩ : Fin m) = j) := by
          constructor <;> (intro h; simp only [Fin.ext_iff] at h ⊢; exact h)
        by_cases hc : (⟨i.val, hlt⟩ : Fin m) = j
        · have hc' : i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := heq.mpr hc
          simp [hc']
        · have hc' : i ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun h => hc (heq.mp h)
          simp [hc, hc']
      rw [hsub, ih ⟨i.val, hlt⟩ (fun j => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
      simp [hne]

/-- Elementary finite pigeonhole: an injection Fin a -> Fin b forces a <= b. -/
private theorem fin_inj_le : ∀ {a b : Nat} (f : Fin a → Fin b), (∀ x y, f x = f y → x = y) → a ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ _⟩)
  | a + 1, b + 1, f, hinj => by
    let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let t : Fin (b + 1) := f last
    let g : Fin a → Fin b := fun x =>
      let y := f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
      have hne : y ≠ t := fun h => by
        have := hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last h
        have hv : x.val = a := congrArg Fin.val this
        exact Nat.ne_of_lt x.isLt hv
      if hy : y.val = b then
        ⟨t.val, by
          have : t.val ≠ b := fun ht => hne (Fin.ext (by omega))
          have htlt := t.isLt
          omega⟩
      else
        ⟨y.val, by have hylt := y.isLt; omega⟩
    have hginj : ∀ x1 x2 : Fin a, g x1 = g x2 → x1 = x2 := by
      intro x1 x2 hg
      simp only [g] at hg
      have hne1 : f ⟨x1.val, Nat.lt_succ_of_lt x1.isLt⟩ ≠ t := fun h =>
        Nat.ne_of_lt x1.isLt (congrArg Fin.val (hinj _ _ h))
      have hne2 : f ⟨x2.val, Nat.lt_succ_of_lt x2.isLt⟩ ≠ t := fun h =>
        Nat.ne_of_lt x2.isLt (congrArg Fin.val (hinj _ _ h))
      split at hg <;> split at hg
      · rename_i h1 h2
        have hfeq : f ⟨x1.val, Nat.lt_succ_of_lt x1.isLt⟩ = f ⟨x2.val, Nat.lt_succ_of_lt x2.isLt⟩ :=
          Fin.ext (by omega)
        have h12 := hinj _ _ hfeq
        simp only [Fin.ext_iff] at h12
        exact Fin.ext h12
      · rename_i h1 h2
        simp only [Fin.ext_iff] at hg
        exact absurd (Fin.ext hg.symm) hne2
      · rename_i h1 h2
        simp only [Fin.ext_iff] at hg
        exact absurd (Fin.ext hg) hne1
      · rename_i h1 h2
        simp only [Fin.ext_iff] at hg
        have hfeq : f ⟨x1.val, Nat.lt_succ_of_lt x1.isLt⟩ = f ⟨x2.val, Nat.lt_succ_of_lt x2.isLt⟩ :=
          Fin.ext hg
        have h12 := hinj _ _ hfeq
        simp only [Fin.ext_iff] at h12
        exact Fin.ext h12
    exact Nat.succ_le_succ (fin_inj_le g hginj)

/-- Bijection between (Fin k -> Bool) and Fin (2^k). -/
private def bitsToFin : (k : Nat) → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, f =>
    let lo := bitsToFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let hi := if f ⟨k, Nat.lt_succ_self k⟩ then 2 ^ k else 0
    ⟨lo.val + hi, by
      have hlo := lo.isLt
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      cases hb : f ⟨k, Nat.lt_succ_self k⟩ <;> simp only [hi, hb, ↓reduceIte, Bool.false_eq_true] <;> omega⟩

private def finToBits : (k : Nat) → Fin (2 ^ k) → (Fin k → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, x => fun i =>
    if h : i.val < k then
      finToBits k ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ⟨i.val, h⟩
    else
      x.val / 2 ^ k == 1

private theorem bitsToFin_inj : ∀ (k : Nat) (f g : Fin k → Bool), bitsToFin k f = bitsToFin k g → f = g
  | 0, _, _, _ => by funext i; exact Fin.elim0 i
  | k + 1, f, g, heq => by
    have hv : (bitsToFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val +
              (if f ⟨k, Nat.lt_succ_self k⟩ then 2 ^ k else 0) =
              (bitsToFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val +
              (if g ⟨k, Nat.lt_succ_self k⟩ then 2 ^ k else 0) :=
      Fin.ext_iff.mp heq
    have hfl := (bitsToFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).isLt
    have hgl := (bitsToFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).isLt
    have hlast : f ⟨k, Nat.lt_succ_self k⟩ = g ⟨k, Nat.lt_succ_self k⟩ := by
      cases hf : f ⟨k, Nat.lt_succ_self k⟩ <;> cases hg : g ⟨k, Nat.lt_succ_self k⟩
      · rfl
      · simp only [hf, hg, ↓reduceIte, Bool.false_eq_true] at hv; omega
      · simp only [hf, hg, ↓reduceIte, Bool.false_eq_true] at hv; omega
      · rfl
    have hlo_eq : bitsToFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                  bitsToFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      apply Fin.ext
      rw [hlast] at hv
      cases hg : g ⟨k, Nat.lt_succ_self k⟩
      · simp only [hg, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hv; exact hv
      · simp only [hg, ↓reduceIte] at hv; omega
    have hpre := bitsToFin_inj k _ _ hlo_eq
    funext i
    by_cases hi : i.val < k
    · exact congrFun hpre ⟨i.val, hi⟩
    · have hilt := i.isLt
      have hi' : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.val = k by omega)
      rw [hi']; exact hlast

private theorem bitsToFin_finToBits : ∀ (k : Nat) (idx : Fin (2 ^ k)), bitsToFin k (finToBits k idx) = idx
  | 0, idx => by
    apply Fin.ext
    have hlt := idx.isLt
    simp only [Nat.pow_zero] at hlt
    simp only [bitsToFin]
    omega
  | k + 1, idx => by
    apply Fin.ext
    simp only [bitsToFin, finToBits]
    have hpos := Nat.two_pow_pos k
    have hlt := idx.isLt
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hlo_sub : (fun i : Fin k => if h : i.val < k then
        finToBits k ⟨idx.val % 2 ^ k, Nat.mod_lt _ hpos⟩ ⟨i.val, h⟩
        else idx.val / 2 ^ k == 1) =
        finToBits k ⟨idx.val % 2 ^ k, Nat.mod_lt _ hpos⟩ := by
      funext i; simp [i.isLt]
    rw [hlo_sub, bitsToFin_finToBits k ⟨idx.val % 2 ^ k, Nat.mod_lt _ hpos⟩]
    have hnotlt : ¬ (k < k) := Nat.lt_irrefl k
    simp only [hnotlt, ↓reduceDIte]
    have hq : idx.val / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hdm : idx.val % 2 ^ k + 2 ^ k * (idx.val / 2 ^ k) = idx.val := by
      rw [Nat.add_comm]; exact Nat.div_add_mod idx.val (2 ^ k)
    match hqv : idx.val / 2 ^ k, hq with
    | 0, _ => simp [hqv] at hdm ⊢; omega
    | 1, _ => simp [hqv] at hdm ⊢; omega
    | d + 2, h => omega

private theorem pow2_le_imp_le {m r : Nat} (h : 2 ^ m ≤ 2 ^ r) : m ≤ r := by
  by_cases hle : m ≤ r
  · exact hle
  · exfalso
    have hgt : r < m := by omega
    have hpow : 2 ^ r < 2 ^ m := Nat.pow_lt_pow_right (by omega) hgt
    omega

/-- Pure F_2 Rank Theorem: If I_m = sum_{k<r} u_k * w_k^T over F_2, then m <= r! -/
theorem f2_identity_rank_le {m r : Nat}
    (u w : Fin r → Fin m → Bool)
    (hfact : ∀ i j : Fin m, xorFold r (fun k => u k i && w k j) = decide (i = j)) :
    m ≤ r := by
  let Phi : (Fin m → Bool) → (Fin r → Bool) :=
    fun x k => xorFold m (fun j => w k j && x j)
  let Psi : (Fin r → Bool) → (Fin m → Bool) :=
    fun y i => xorFold r (fun k => u k i && y k)
  have hleft_inv : ∀ x : Fin m → Bool, Psi (Phi x) = x := by
    intro x; funext i
    simp only [Psi, Phi]
    have h1 : (fun k => u k i && xorFold m (fun j => w k j && x j)) =
              (fun k => xorFold m (fun j => u k i && (w k j && x j))) := by
      funext k; exact (xorFold_and_left m (u k i) (fun j => w k j && x j)).symm
    rw [h1, xorFold_comm]
    have h2 : (fun j => xorFold r (fun k => u k i && (w k j && x j))) =
              (fun j => xorFold r (fun k => (u k i && w k j) && x j)) := by
      funext j; congr 1; funext k; cases u k i <;> cases w k j <;> cases x j <;> rfl
    rw [h2]
    have h3 : (fun j => xorFold r (fun k => (u k i && w k j) && x j)) =
              (fun j => xorFold r (fun k => u k i && w k j) && x j) := by
      funext j; exact xorFold_and_right r (fun k => u k i && w k j) (x j)
    rw [h3]
    have h4 : (fun j => xorFold r (fun k => u k i && w k j) && x j) =
              (fun j => decide (i = j) && x j) := by
      funext j; rw [hfact i j]
    rw [h4, xorFold_delta]
  have hPhi_inj : ∀ x y : Fin m → Bool, Phi x = Phi y → x = y := by
    intro x y h
    rw [← hleft_inv x, ← hleft_inv y, h]
  let fFin : Fin (2 ^ m) → Fin (2 ^ r) := fun idx => bitsToFin r (Phi (finToBits m idx))
  have hfFin_inj : ∀ a b : Fin (2 ^ m), fFin a = fFin b → a = b := by
    intro a b hab
    have hPhi := bitsToFin_inj r _ _ hab
    have hbits := hPhi_inj _ _ hPhi
    rw [← bitsToFin_finToBits m a, ← bitsToFin_finToBits m b, hbits]
  exact pow2_le_imp_le (fin_inj_le fFin hfFin_inj)

/-- Linearity of dot2 in the second argument. -/
theorem dot2_xor_right {n : Nat} (v a b : Vec2 n) :
    dot2 v (xor2 a b) = xor (dot2 v a) (dot2 v b) := by
  simp only [dot2, xor2]
  have h : (fun i => v i && xor (a i) (b i)) = (fun i => xor (v i && a i) (v i && b i)) := by
    funext i; cases v i <;> cases a i <;> cases b i <;> rfl
  rw [h, xorFold_xor]

theorem dot2_zero_right {n : Nat} (v : Vec2 n) : dot2 v (fun _ => false) = false := by
  simp only [dot2]
  have h : (fun i : Fin n => v i && false) = (fun _ => false) := by funext i; simp
  rw [h, xorFold_false]

theorem xor2_self {n : Nat} (p : Vec2 n) : xor2 p p = (fun _ => false) := by
  funext i; simp [xor2]

/-- A collection of m half-cube fibers (p_i, v_i) in (Z/4Z)^n is 4-AP-compatible iff
    for all i != j, <v_i, p_i ^ p_j> = 1 OR <v_j, p_i ^ p_j> = 1. -/
def HalfCubeCompatible {n m : Nat} (p v : Fin m → Vec2 n) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    dot2 (v i) (xor2 (p i) (p j)) = true ∨ dot2 (v j) (xor2 (p i) (p j)) = true

private def featU {n m : Nat} (p v : Fin m → Vec2 n) (a : Fin (n + 1)) (i : Fin m) : Bool :=
  if h : a.val < n then v i ⟨a.val, h⟩
  else !(dot2 (v i) (p i))

private def featV {n m : Nat} (p : Fin m → Vec2 n) (a : Fin (n + 1)) (j : Fin m) : Bool :=
  if h : a.val < n then p j ⟨a.val, h⟩
  else true

private theorem feat_eval {n m : Nat} (p v : Fin m → Vec2 n) (i j : Fin m) :
    xorFold (n + 1) (fun a => featU p v a i && featV p a j) = !(dot2 (v i) (xor2 (p i) (p j))) := by
  simp only [xorFold]
  have hsub : (fun a : Fin n => featU p v ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ i && featV p ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ j) =
              (fun a : Fin n => v i a && p j a) := by
    funext a; simp [featU, featV, a.isLt]
  rw [hsub]
  have hlast : (featU p v ⟨n, Nat.lt_succ_self n⟩ i && featV p ⟨n, Nat.lt_succ_self n⟩ j) = !(dot2 (v i) (p i)) := by
    simp [featU, featV]
  rw [hlast, dot2_xor_right]
  change xor (dot2 (v i) (p j)) (!(dot2 (v i) (p i))) = !(xor (dot2 (v i) (p i)) (dot2 (v i) (p j)))
  cases dot2 (v i) (p i) <;> cases dot2 (v i) (p j) <;> rfl

/-- Helper: xorFold splits over addition p + q. -/
private theorem xorFold_add (p q : Nat) (fn : Fin (p + q) → Bool) :
    xorFold (p + q) fn =
    xor (xorFold p (fun i => fn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩))
        (xorFold q (fun j => fn ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩)) := by
  induction q with
  | zero => simp [xorFold]
  | succ q ihq =>
    have h1 := ihq (fun x => fn ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
    change xor (xorFold (p + q) (fun x => fn ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)) (fn ⟨p + q, Nat.lt_succ_self (p + q)⟩) =
           xor (xorFold p (fun i => fn ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p (q + 1))⟩))
               (xor (xorFold q (fun j => fn ⟨p + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) p⟩))
                    (fn ⟨p + q, Nat.lt_succ_self (p + q)⟩))
    rw [h1]
    generalize xorFold p (fun i => fn ⟨i.val, _⟩) = a
    generalize xorFold q (fun j => fn ⟨p + j.val, _⟩) = b
    generalize fn ⟨p + q, _⟩ = c
    cases a <;> cases b <;> cases c <;> rfl

private theorem xorFold_cast {n m : Nat} (hnm : n = m) (fn : Fin n → Bool) :
    xorFold n fn = xorFold m (fun x => fn ⟨x.val, hnm ▸ x.isLt⟩) := by
  subst hnm; rfl

/-- Helper: xorFold flattens over multiplication a * r. -/
private theorem xorFold_mul (a r : Nat) (h : Fin (a * r) → Bool) :
    xorFold (a * r) h =
    xorFold a (fun i => xorFold r (fun j =>
      h ⟨i.val * r + j.val, by
        have hi := i.isLt; have hj := j.isLt
        have : i.val * r + r ≤ a * r := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r hi
        omega⟩)) := by
  induction a with
  | zero =>
    rw [xorFold_cast (Nat.zero_mul r) h]; rfl
  | succ a ih =>
    rw [xorFold_cast (Nat.succ_mul a r) h, xorFold_add (a * r) r, ih]
    rfl

/-- Helper: product of two xorFolds equals double xorFold over Fin (r * r). -/
private theorem and_xorFold_eq_flat (r : Nat) (f g : Fin r → Bool) :
    (xorFold r f && xorFold r g) =
    xorFold (r * r) (fun idx =>
      f ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩ &&
      g ⟨idx.val % r, Nat.mod_lt _ (by
        have h := idx.isLt
        by_cases hr : r = 0
        · subst hr; simp at h
        · omega)⟩) := by
  rw [xorFold_mul r r]
  have h1 : (fun i : Fin r => xorFold r (fun j : Fin r =>
      f ⟨(i.val * r + j.val) / r, Nat.div_lt_of_lt_mul (by
        have hi := i.isLt; have hj := j.isLt
        have : i.val * r + r ≤ r * r := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r hi
        omega)⟩ &&
      g ⟨(i.val * r + j.val) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) =
      (fun i : Fin r => f i && xorFold r g) := by
    funext i
    have hrpos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hinner : (fun j : Fin r =>
        f ⟨(i.val * r + j.val) / r, Nat.div_lt_of_lt_mul (by
          have hi := i.isLt; have hj := j.isLt
          have : i.val * r + r ≤ r * r := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r hi
          omega)⟩ &&
        g ⟨(i.val * r + j.val) % r, Nat.mod_lt _ hrpos⟩) =
        (fun j : Fin r => f i && g j) := by
      funext j
      have hdiv : (i.val * r + j.val) / r = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hrpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (i.val * r + j.val) % r = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      congr 1
      · congr 1; exact Fin.ext hdiv
      · congr 1; exact Fin.ext hmod
    rw [hinner, xorFold_and_left]
  rw [h1, xorFold_and_right]

/-- MASTER THEOREM 3 (Universal Hadamard-Rank Half-Cube Collapse — ALL n >= 1!):
    Any collection of m pairwise 4-AP-compatible half-cube fibers in (Z/4Z)^n
    satisfies m <= (n + 1)^2! -/
theorem hadamard_halfcube_bound {n m : Nat} (p v : Fin m → Vec2 n)
    (hcomp : HalfCubeCompatible p v) : m ≤ (n + 1) * (n + 1) := by
  let r := n + 1
  let U : Fin (r * r) → Fin m → Bool := fun idx i =>
    let a : Fin r := ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩
    let b : Fin r := ⟨idx.val % r, Nat.mod_lt _ (Nat.succ_pos n)⟩
    featU p v a i && featV p b i
  let W : Fin (r * r) → Fin m → Bool := fun idx j =>
    let a : Fin r := ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩
    let b : Fin r := ⟨idx.val % r, Nat.mod_lt _ (Nat.succ_pos n)⟩
    featV p a j && featU p v b j
  apply f2_identity_rank_le U W
  intro i j
  have hterm : (fun idx : Fin (r * r) => U idx i && W idx j) =
               (fun idx : Fin (r * r) =>
                 (featU p v ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩ i &&
                  featV p ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩ j) &&
                 (featU p v ⟨idx.val % r, Nat.mod_lt _ (Nat.succ_pos n)⟩ j &&
                  featV p ⟨idx.val % r, Nat.mod_lt _ (Nat.succ_pos n)⟩ i)) := by
    funext idx; simp only [U, W]
    cases featU p v _ i <;> cases featV p _ i <;> cases featV p _ j <;> cases featU p v _ j <;> rfl
  rw [hterm, ← and_xorFold_eq_flat r
    (fun a => featU p v a i && featV p a j)
    (fun b => featU p v b j && featV p b i)]
  rw [feat_eval p v i j, feat_eval p v j i]
  by_cases hij : i = j
  · subst hij
    rw [xor2_self, dot2_zero_right]; simp
  · have hc := hcomp i j hij
    have hsym : xor2 (p j) (p i) = xor2 (p i) (p j) := by
      funext k; simp only [xor2]; cases p i k <;> cases p j k <;> rfl
    rw [hsym]
    simp only [hij, decide_false]
    rcases hc with h1 | h2
    · rw [h1]; simp
    · rw [h2]; simp

/-- Auxiliary exponential domination: (n + 1)^2 < 2^n for all n >= 6. -/
theorem sq_succ_lt_two_pow : ∀ n : Nat, n ≥ 6 → (n + 1) * (n + 1) < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k ≥ 6
    · have hih := ih hk
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hstep : (k + 2) * (k + 2) ≤ 2 * ((k + 1) * (k + 1)) := by
        have hk2 : k * k ≥ 36 := Nat.mul_le_mul hk hk
        have h1 : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      have hk12 : k + 1 + 1 = k + 2 := rfl
      rw [hk12]
      omega
    · have : k = 5 := by omega
      subst this; decide

/-- COROLLARY (Sharp Half-Density Collapse for ALL n >= 6):
    For every n >= 6, NO 2^n-half-cube (exact half-density 4^n/2) 4-AP-free set exists in (Z/4Z)^n. -/
theorem no_full_halfcube_n_ge_6 {n : Nat} (hn : n ≥ 6)
    (p v : Fin (2 ^ n) → Vec2 n) (hcomp : HalfCubeCompatible p v) : False := by
  have h1 := hadamard_halfcube_bound p v hcomp
  have h2 := sq_succ_lt_two_pow n hn
  omega

end Z4Cap128
