import Z4Cap128.FiberChar
import Z4Cap128.Witness128
import Z4Cap128.HadamardCollapse

namespace Z4Cap128.Challenge

theorem is4APFree_iff_fiber_diff_target {n : Nat} (S : Vec4 n → Bool) :
    Is4APFree S ↔
      ∀ p1 p2 : Vec2 n, p1 ≠ p2 →
        ¬ (InDiffSet (fiber S p1) (xor2 p1 p2) ∧ InDiffSet (fiber S p2) (xor2 p1 p2)) := by
  sorry

theorem alpha4_Z4_4_exact_128_target :
    (∃ S : Vec4 4 → Bool, Is4APFree S ∧ cardZ4_4 S = 128) ∧
    (∀ S : Vec4 4 → Bool, Is4APFree S → cardZ4_4 S ≤ 128) := by
  sorry

theorem hadamard_halfcube_bound_target {n m : Nat} (p v : Fin m → Vec2 n)
    (hcomp : HalfCubeCompatible p v) : m ≤ (n + 1) * (n + 1) := by
  sorry

theorem no_full_halfcube_n_ge_6_target {n : Nat} (hn : n ≥ 6)
    (p v : Fin (2 ^ n) → Vec2 n) (hcomp : HalfCubeCompatible p v) : False := by
  sorry

end Z4Cap128.Challenge
