import Std

/-!
A five-bit coordinate model for the 424-point construction.
An entry of row p records allowed high bits above parity p.
On [0,32), xor is vector addition and bitwise and selects common ones.
We check the fiber difference criterion, without enumerating all quadruples.
-/
namespace Z4Cap128.FiveWitness

def normals : Array Nat := #[
   0, 1, 7, 2, 5, 6, 3, 4, 1,16, 2, 7,22,21, 4,19,
  11,28,13,14,31,26, 8,25,27,12,29,30,15,10,24, 9]

def parity (n : Nat) : Bool :=
  (n ^^^ (n >>> 1) ^^^ (n >>> 2) ^^^ (n >>> 3) ^^^ (n >>> 4)) &&& 1 == 1

def member (p q : Nat) : Bool :=
  ((p >= 8 || q < 8) && !parity (normals[p]! &&& q)) ||
  (p == 1 && (q == 9 || q == 11 || q == 13 || q == 15))

def points := List.range 32

def weight : Nat :=
  (points.map fun p => (points.filter (member p)).length).sum

def occurs (p d : Nat) : Bool :=
  points.any fun q => member p q && member p (q ^^^ d)

def compatible : Bool :=
  points.all fun p => points.all fun r =>
    p == r || !(occurs p (p ^^^ r) && occurs r (p ^^^ r))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem dimensions : normals.size = 32 ∧ normals.toList.all (· < 32) = true := by decide
theorem weight_eq : weight = 424 := by decide
theorem difference_test : compatible = true := by decide

#print axioms dimensions
#print axioms weight_eq
#print axioms difference_test
end Z4Cap128.FiveWitness
