/-
TiltedCH.lean
Pure-Init Lean 4.36.0 formalization of the core algebraic, order-theoretic,
and combinatorial theorems underlying:
  "Universal Tracial Collapse of Two-Setting Binary Bell Functionals and
   Resolution of the Liang-Vertesi-Brunner Conjecture"
Author: Lluis Eriksson

Dependencies: Lean 4 core Init only (zero Mathlib, zero external libraries).
Verification constraints:
  - Compiled with -DwarningAsError=true
  - Zero sorry, zero admit, zero native_decide
  - All theorem axioms strictly within {propext, Quot.sound}
-/

namespace TiltedCH

/-! ## Section 1: General Associative Ring & Commutator Polar-Symmetry Identities

These theorems hold in ANY unital associative ring R (covering all finite-dimensional
matrix algebras M_d(C) and all tracial von Neumann algebras simultaneously).
-/

class AssocRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

section AssocRingLemmas

variable {R : Type} [AssocRing R]

local notation "𝟘" => AssocRing.zero (R := R)
local notation "𝟙" => AssocRing.one (R := R)
local infixl:65 " ⊞ " => AssocRing.add
local prefix:75 "⊖" => AssocRing.neg
local infixl:70 " ⊙ " => AssocRing.mul

private def rsub (a b : R) : R := a ⊞ (⊖b)
local infixl:65 " ⊟ " => rsub

theorem add_zero_r (a : R) : a ⊞ 𝟘 = a := by
  rw [AssocRing.add_comm, AssocRing.zero_add]

theorem neg_add_r (a : R) : (⊖a) ⊞ a = 𝟘 := by
  rw [AssocRing.add_comm, AssocRing.add_neg]

theorem add_left_cancel_r {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖a) ⊞ (a ⊞ b) = (⊖a) ⊞ (a ⊞ c) := congrArg (AssocRing.add (⊖a)) h
  rw [← AssocRing.add_assoc, ← AssocRing.add_assoc, neg_add_r, AssocRing.zero_add, AssocRing.zero_add] at h1
  exact h1

theorem neg_unique_r {a b : R} (h : a ⊞ b = 𝟘) : b = ⊖a := by
  apply add_left_cancel_r (a := a)
  rw [h, AssocRing.add_neg]

theorem neg_neg_r (a : R) : ⊖(⊖a) = a := by
  symm
  apply neg_unique_r
  exact neg_add_r a

theorem mul_zero_r (a : R) : a ⊙ 𝟘 = 𝟘 := by
  have h : (a ⊙ 𝟘) ⊞ (a ⊙ 𝟘) = (a ⊙ 𝟘) ⊞ 𝟘 := by
    rw [← AssocRing.left_distrib, AssocRing.zero_add, add_zero_r]
  exact add_left_cancel_r h

theorem zero_mul_r (a : R) : 𝟘 ⊙ a = 𝟘 := by
  have h : (𝟘 ⊙ a) ⊞ (𝟘 ⊙ a) = (𝟘 ⊙ a) ⊞ 𝟘 := by
    rw [← AssocRing.right_distrib, AssocRing.zero_add, add_zero_r]
  exact add_left_cancel_r h

theorem mul_neg_r (a b : R) : a ⊙ (⊖b) = ⊖(a ⊙ b) := by
  apply neg_unique_r
  rw [← AssocRing.left_distrib, AssocRing.add_neg, mul_zero_r]

theorem neg_mul_r (a b : R) : (⊖a) ⊙ b = ⊖(a ⊙ b) := by
  apply neg_unique_r
  rw [← AssocRing.right_distrib, AssocRing.add_neg, zero_mul_r]

theorem neg_add_distrib_r (a b : R) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  symm
  apply neg_unique_r
  calc
    (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
        = a ⊞ (b ⊞ ((⊖a) ⊞ (⊖b))) := AssocRing.add_assoc _ _ _
    _ = a ⊞ ((⊖a) ⊞ (b ⊞ (⊖b))) := by
          rw [← AssocRing.add_assoc b (⊖a) (⊖b), AssocRing.add_comm b (⊖a), AssocRing.add_assoc]
    _ = a ⊞ ((⊖a) ⊞ 𝟘) := by rw [AssocRing.add_neg]
    _ = a ⊞ (⊖a) := by rw [add_zero_r]
    _ = 𝟘 := AssocRing.add_neg a

theorem mul_sub_r (a b c : R) : a ⊙ (b ⊟ c) = (a ⊙ b) ⊟ (a ⊙ c) := by
  unfold rsub
  rw [AssocRing.left_distrib, mul_neg_r]

theorem sub_mul_r (a b c : R) : (a ⊟ b) ⊙ c = (a ⊙ c) ⊟ (b ⊙ c) := by
  unfold rsub
  rw [AssocRing.right_distrib, neg_mul_r]

/-- Commutator w = v0*v1 - v1*v0 of two involutions anticommutes with v0. -/
theorem commutator_anticomm_left {v0 v1 : R} (h0 : v0 ⊙ v0 = 𝟙) :
    ((v0 ⊙ v1) ⊟ (v1 ⊙ v0)) ⊙ v0 ⊞ v0 ⊙ ((v0 ⊙ v1) ⊟ (v1 ⊙ v0)) = 𝟘 := by
  rw [sub_mul_r, mul_sub_r]
  rw [AssocRing.mul_assoc v1 v0 v0, h0, AssocRing.mul_one]
  rw [← AssocRing.mul_assoc v0 v0 v1, h0, AssocRing.one_mul]
  rw [AssocRing.mul_assoc v0 v1 v0]
  unfold rsub
  calc
    ((v0 ⊙ (v1 ⊙ v0)) ⊞ (⊖v1)) ⊞ (v1 ⊞ (⊖(v0 ⊙ (v1 ⊙ v0))))
        = (v0 ⊙ (v1 ⊙ v0)) ⊞ (((⊖v1) ⊞ v1) ⊞ (⊖(v0 ⊙ (v1 ⊙ v0)))) := by
          rw [AssocRing.add_assoc, AssocRing.add_assoc]
    _ = (v0 ⊙ (v1 ⊙ v0)) ⊞ (𝟘 ⊞ (⊖(v0 ⊙ (v1 ⊙ v0)))) := by rw [neg_add_r]
    _ = (v0 ⊙ (v1 ⊙ v0)) ⊞ (⊖(v0 ⊙ (v1 ⊙ v0))) := by rw [AssocRing.zero_add]
    _ = 𝟘 := AssocRing.add_neg _

/-- Commutator w = v0*v1 - v1*v0 of two involutions anticommutes with v1. -/
theorem commutator_anticomm_right {v0 v1 : R} (h1 : v1 ⊙ v1 = 𝟙) :
    ((v0 ⊙ v1) ⊟ (v1 ⊙ v0)) ⊙ v1 ⊞ v1 ⊙ ((v0 ⊙ v1) ⊟ (v1 ⊙ v0)) = 𝟘 := by
  rw [sub_mul_r, mul_sub_r]
  rw [AssocRing.mul_assoc v0 v1 v1, h1, AssocRing.mul_one]
  rw [← AssocRing.mul_assoc v1 v1 v0, h1, AssocRing.one_mul]
  rw [AssocRing.mul_assoc v1 v0 v1]
  unfold rsub
  calc
    (v0 ⊞ (⊖(v1 ⊙ (v0 ⊙ v1)))) ⊞ ((v1 ⊙ (v0 ⊙ v1)) ⊞ (⊖v0))
        = v0 ⊞ (((⊖(v1 ⊙ (v0 ⊙ v1))) ⊞ (v1 ⊙ (v0 ⊙ v1))) ⊞ (⊖v0)) := by
          rw [AssocRing.add_assoc, AssocRing.add_assoc]
    _ = v0 ⊞ (𝟘 ⊞ (⊖v0)) := by rw [neg_add_r]
    _ = v0 ⊞ (⊖v0) := by rw [AssocRing.zero_add]
    _ = 𝟘 := AssocRing.add_neg _

/-- Anticommutator c = v0*v1 + v1*v0 commutes with v0. -/
theorem anticommutator_comm_left {v0 v1 : R} (h0 : v0 ⊙ v0 = 𝟙) :
    ((v0 ⊙ v1) ⊞ (v1 ⊙ v0)) ⊙ v0 = v0 ⊙ ((v0 ⊙ v1) ⊞ (v1 ⊙ v0)) := by
  rw [AssocRing.right_distrib, AssocRing.left_distrib]
  rw [AssocRing.mul_assoc v1 v0 v0, h0, AssocRing.mul_one]
  rw [← AssocRing.mul_assoc v0 v0 v1, h0, AssocRing.one_mul]
  rw [AssocRing.mul_assoc v0 v1 v0, AssocRing.add_comm]

/-- Anticommutator c = v0*v1 + v1*v0 commutes with v1. -/
theorem anticommutator_comm_right {v0 v1 : R} (h1 : v1 ⊙ v1 = 𝟙) :
    ((v0 ⊙ v1) ⊞ (v1 ⊙ v0)) ⊙ v1 = v1 ⊙ ((v0 ⊙ v1) ⊞ (v1 ⊙ v0)) := by
  rw [AssocRing.right_distrib, AssocRing.left_distrib]
  rw [AssocRing.mul_assoc v0 v1 v1, h1, AssocRing.mul_one]
  rw [← AssocRing.mul_assoc v1 v1 v0, h1, AssocRing.one_mul]
  rw [AssocRing.mul_assoc v1 v0 v1, AssocRing.add_comm]

/-- Any element anticommuting with v has its square commuting with v. -/
theorem anticomm_sq_comm {w v : R} (h : w ⊙ v ⊞ v ⊙ w = 𝟘) :
    (w ⊙ w) ⊙ v = v ⊙ (w ⊙ w) := by
  have hwv : w ⊙ v = ⊖(v ⊙ w) := by
    have h' : v ⊙ w ⊞ w ⊙ v = 𝟘 := by rw [AssocRing.add_comm]; exact h
    exact neg_unique_r h'
  calc
    (w ⊙ w) ⊙ v = w ⊙ (w ⊙ v) := AssocRing.mul_assoc _ _ _
    _ = w ⊙ (⊖(v ⊙ w)) := by rw [hwv]
    _ = ⊖(w ⊙ (v ⊙ w)) := mul_neg_r _ _
    _ = ⊖((w ⊙ v) ⊙ w) := by rw [← AssocRing.mul_assoc]
    _ = ⊖((⊖(v ⊙ w)) ⊙ w) := by rw [hwv]
    _ = ⊖(⊖((v ⊙ w) ⊙ w)) := by rw [neg_mul_r]
    _ = (v ⊙ w) ⊙ w := neg_neg_r _
    _ = v ⊙ (w ⊙ w) := AssocRing.mul_assoc _ _ _

/-- Pythagorean involution identity: c^2 - w^2 = 4*1 where c = v0*v1 + v1*v0 and w = v0*v1 - v1*v0. -/
theorem pythagorean_involution_identity {v0 v1 : R} (h0 : v0 ⊙ v0 = 𝟙) (h1 : v1 ⊙ v1 = 𝟙) :
    let c := (v0 ⊙ v1) ⊞ (v1 ⊙ v0)
    let w := (v0 ⊙ v1) ⊟ (v1 ⊙ v0)
    (c ⊙ c) ⊟ (w ⊙ w) = ((𝟙 ⊞ 𝟙) ⊞ (𝟙 ⊞ 𝟙)) := by
  intro c w
  have hp : (v0 ⊙ v1) ⊙ (v1 ⊙ v0) = 𝟙 := by
    calc
      (v0 ⊙ v1) ⊙ (v1 ⊙ v0) = v0 ⊙ ((v1 ⊙ v1) ⊙ v0) := by
        rw [AssocRing.mul_assoc, ← AssocRing.mul_assoc v1 v1 v0]
      _ = v0 ⊙ (𝟙 ⊙ v0) := by rw [h1]
      _ = v0 ⊙ v0 := by rw [AssocRing.one_mul]
      _ = 𝟙 := h0
  have hq : (v1 ⊙ v0) ⊙ (v0 ⊙ v1) = 𝟙 := by
    calc
      (v1 ⊙ v0) ⊙ (v0 ⊙ v1) = v1 ⊙ ((v0 ⊙ v0) ⊙ v1) := by
        rw [AssocRing.mul_assoc, ← AssocRing.mul_assoc v0 v0 v1]
      _ = v1 ⊙ (𝟙 ⊙ v1) := by rw [h0]
      _ = v1 ⊙ v1 := by rw [AssocRing.one_mul]
      _ = 𝟙 := h1
  let x := v0 ⊙ v1
  let y := v1 ⊙ v0
  have hc : c ⊙ c = ((x ⊙ x) ⊞ (y ⊙ y)) ⊞ (𝟙 ⊞ 𝟙) := by
    change (x ⊞ y) ⊙ (x ⊞ y) = ((x ⊙ x) ⊞ (y ⊙ y)) ⊞ (𝟙 ⊞ 𝟙)
    rw [AssocRing.right_distrib, AssocRing.left_distrib, AssocRing.left_distrib]
    change ((x ⊙ x) ⊞ ((v0 ⊙ v1) ⊙ (v1 ⊙ v0))) ⊞ (((v1 ⊙ v0) ⊙ (v0 ⊙ v1)) ⊞ (y ⊙ y)) = _
    rw [hp, hq]
    calc
      ((x ⊙ x) ⊞ 𝟙) ⊞ (𝟙 ⊞ (y ⊙ y))
          = (x ⊙ x) ⊞ (𝟙 ⊞ (𝟙 ⊞ (y ⊙ y))) := AssocRing.add_assoc _ _ _
      _ = (x ⊙ x) ⊞ ((y ⊙ y) ⊞ (𝟙 ⊞ 𝟙)) := by
            rw [← AssocRing.add_assoc 𝟙 𝟙 (y ⊙ y), AssocRing.add_comm (𝟙 ⊞ 𝟙) (y ⊙ y)]
      _ = ((x ⊙ x) ⊞ (y ⊙ y)) ⊞ (𝟙 ⊞ 𝟙) := (AssocRing.add_assoc _ _ _).symm
  have hw : w ⊙ w = ((x ⊙ x) ⊞ (y ⊙ y)) ⊟ (𝟙 ⊞ 𝟙) := by
    change (x ⊟ y) ⊙ (x ⊟ y) = ((x ⊙ x) ⊞ (y ⊙ y)) ⊟ (𝟙 ⊞ 𝟙)
    rw [sub_mul_r, mul_sub_r, mul_sub_r]
    change ((x ⊙ x) ⊟ ((v0 ⊙ v1) ⊙ (v1 ⊙ v0))) ⊟ (((v1 ⊙ v0) ⊙ (v0 ⊙ v1)) ⊟ (y ⊙ y)) = _
    rw [hp, hq]
    unfold rsub
    rw [neg_add_distrib_r, neg_neg_r]
    calc
      ((x ⊙ x) ⊞ (⊖𝟙)) ⊞ ((⊖𝟙) ⊞ (y ⊙ y))
          = (x ⊙ x) ⊞ ((⊖𝟙) ⊞ ((⊖𝟙) ⊞ (y ⊙ y))) := AssocRing.add_assoc _ _ _
      _ = (x ⊙ x) ⊞ ((y ⊙ y) ⊞ ((⊖𝟙) ⊞ (⊖𝟙))) := by
            rw [← AssocRing.add_assoc (⊖𝟙) (⊖𝟙) (y ⊙ y), AssocRing.add_comm ((⊖𝟙) ⊞ (⊖𝟙)) (y ⊙ y)]
      _ = ((x ⊙ x) ⊞ (y ⊙ y)) ⊞ (⊖(𝟙 ⊞ 𝟙)) := by
            rw [← AssocRing.add_assoc, ← neg_add_distrib_r]
  rw [hc, hw]
  let s := (x ⊙ x) ⊞ (y ⊙ y)
  let two := 𝟙 ⊞ 𝟙
  change (s ⊞ two) ⊟ (s ⊟ two) = two ⊞ two
  unfold rsub
  rw [neg_add_distrib_r, neg_neg_r]
  calc
    (s ⊞ two) ⊞ ((⊖s) ⊞ two)
        = (s ⊞ (⊖s)) ⊞ (two ⊞ two) := by
          rw [AssocRing.add_assoc, ← AssocRing.add_assoc two (⊖s) two, AssocRing.add_comm two (⊖s)]
          rw [AssocRing.add_assoc (⊖s) two two, ← AssocRing.add_assoc]
    _ = 𝟘 ⊞ (two ⊞ two) := by rw [AssocRing.add_neg]
    _ = two ⊞ two := AssocRing.zero_add _

/-- Linear combination square identity: for central a, b and involutions v0, v1,
    (a*v0 + b*v1)^2 = (a^2 + b^2)*1 + (a*b)*(v0*v1 + v1*v0). -/
theorem linear_comb_involution_sq {a b v0 v1 : R}
    (h0 : v0 ⊙ v0 = 𝟙) (h1 : v1 ⊙ v1 = 𝟙)
    (ha0 : a ⊙ v0 = v0 ⊙ a) (ha1 : a ⊙ v1 = v1 ⊙ a)
    (hb0 : b ⊙ v0 = v0 ⊙ b) (hb1 : b ⊙ v1 = v1 ⊙ b)
    (hab : a ⊙ b = b ⊙ a) :
    ((a ⊙ v0) ⊞ (b ⊙ v1)) ⊙ ((a ⊙ v0) ⊞ (b ⊙ v1)) =
      ((a ⊙ a) ⊞ (b ⊙ b)) ⊞ ((a ⊙ b) ⊙ ((v0 ⊙ v1) ⊞ (v1 ⊙ v0))) := by
  have t1 : (a ⊙ v0) ⊙ (a ⊙ v0) = a ⊙ a := by
    calc
      (a ⊙ v0) ⊙ (a ⊙ v0) = a ⊙ ((v0 ⊙ a) ⊙ v0) := by
        rw [AssocRing.mul_assoc, ← AssocRing.mul_assoc v0 a v0]
      _ = a ⊙ ((a ⊙ v0) ⊙ v0) := by rw [← ha0]
      _ = a ⊙ (a ⊙ (v0 ⊙ v0)) := by rw [AssocRing.mul_assoc a v0 v0]
      _ = a ⊙ a := by rw [h0, AssocRing.mul_one]
  have t4 : (b ⊙ v1) ⊙ (b ⊙ v1) = b ⊙ b := by
    calc
      (b ⊙ v1) ⊙ (b ⊙ v1) = b ⊙ ((v1 ⊙ b) ⊙ v1) := by
        rw [AssocRing.mul_assoc, ← AssocRing.mul_assoc v1 b v1]
      _ = b ⊙ ((b ⊙ v1) ⊙ v1) := by rw [← hb1]
      _ = b ⊙ (b ⊙ (v1 ⊙ v1)) := by rw [AssocRing.mul_assoc b v1 v1]
      _ = b ⊙ b := by rw [h1, AssocRing.mul_one]
  have t2 : (a ⊙ v0) ⊙ (b ⊙ v1) = (a ⊙ b) ⊙ (v0 ⊙ v1) := by
    calc
      (a ⊙ v0) ⊙ (b ⊙ v1) = a ⊙ ((v0 ⊙ b) ⊙ v1) := by
        rw [AssocRing.mul_assoc, ← AssocRing.mul_assoc v0 b v1]
      _ = a ⊙ ((b ⊙ v0) ⊙ v1) := by rw [← hb0]
      _ = (a ⊙ b) ⊙ (v0 ⊙ v1) := by
        rw [AssocRing.mul_assoc b v0 v1, ← AssocRing.mul_assoc a b (v0 ⊙ v1)]
  have t3 : (b ⊙ v1) ⊙ (a ⊙ v0) = (a ⊙ b) ⊙ (v1 ⊙ v0) := by
    calc
      (b ⊙ v1) ⊙ (a ⊙ v0) = b ⊙ ((v1 ⊙ a) ⊙ v0) := by
        rw [AssocRing.mul_assoc, ← AssocRing.mul_assoc v1 a v0]
      _ = b ⊙ ((a ⊙ v1) ⊙ v0) := by rw [← ha1]
      _ = (b ⊙ a) ⊙ (v1 ⊙ v0) := by
        rw [AssocRing.mul_assoc a v1 v0, ← AssocRing.mul_assoc b a (v1 ⊙ v0)]
      _ = (a ⊙ b) ⊙ (v1 ⊙ v0) := by rw [hab]
  rw [AssocRing.right_distrib, AssocRing.left_distrib, AssocRing.left_distrib]
  rw [t1, t2, t3, t4, AssocRing.left_distrib]
  let aa := a ⊙ a
  let bb := b ⊙ b
  let m1 := (a ⊙ b) ⊙ (v0 ⊙ v1)
  let m2 := (a ⊙ b) ⊙ (v1 ⊙ v0)
  change (aa ⊞ m1) ⊞ (m2 ⊞ bb) = (aa ⊞ bb) ⊞ (m1 ⊞ m2)
  calc
    (aa ⊞ m1) ⊞ (m2 ⊞ bb)
        = aa ⊞ (m1 ⊞ (m2 ⊞ bb)) := AssocRing.add_assoc _ _ _
    _ = aa ⊞ (bb ⊞ (m1 ⊞ m2)) := by
          rw [← AssocRing.add_assoc m1 m2 bb, AssocRing.add_comm (m1 ⊞ m2) bb]
    _ = (aa ⊞ bb) ⊞ (m1 ⊞ m2) := (AssocRing.add_assoc _ _ _).symm

/-- Normal polar sign-flip vanishing on any tracial algebra into any 2-cancellable
    additive codomain G (instantiating directly to C, R, Q, or Z):
    if tau : R -> G is additive and tracial, u*v + v*u = 0, and u_adj*u = p = u*u_adj,
    then tau(p*v) = zeroG. -/
theorem polar_sign_flip_tracial
    {G : Type} (addG : G → G → G) (zeroG : G)
    (htwo_cancel : ∀ g : G, addG g g = zeroG → g = zeroG)
    (tau : R → G)
    (htau_add : ∀ x y : R, tau (x ⊞ y) = addG (tau x) (tau y))
    (htau_zero : tau 𝟘 = zeroG)
    (htau_tr : ∀ x y : R, tau (x ⊙ y) = tau (y ⊙ x))
    {u u_adj p v : R}
    (hanti : u ⊙ v ⊞ v ⊙ u = 𝟘)
    (hleft : u_adj ⊙ u = p)
    (hright : u ⊙ u_adj = p) :
    tau (p ⊙ v) = zeroG := by
  have h1 : tau (u_adj ⊙ (u ⊙ v ⊞ v ⊙ u)) = zeroG := by
    rw [hanti, mul_zero_r, htau_zero]
  rw [AssocRing.left_distrib, htau_add] at h1
  have hterm1 : tau (u_adj ⊙ (u ⊙ v)) = tau (p ⊙ v) := by
    rw [← AssocRing.mul_assoc, hleft]
  have hterm2 : tau (u_adj ⊙ (v ⊙ u)) = tau (p ⊙ v) := by
    calc
      tau (u_adj ⊙ (v ⊙ u)) = tau ((u_adj ⊙ v) ⊙ u) := by rw [← AssocRing.mul_assoc]
      _ = tau (u ⊙ (u_adj ⊙ v)) := htau_tr _ _
      _ = tau ((u ⊙ u_adj) ⊙ v) := by rw [← AssocRing.mul_assoc]
      _ = tau (p ⊙ v) := by rw [hright]
  rw [hterm1, hterm2] at h1
  exact htwo_cancel (tau (p ⊙ v)) h1

end AssocRingLemmas

/-! ## Section 2: Exact Ordered Ring Z[sqrt(2)] & Critical Thresholds -/

/-- Exact element a + b*sqrt(2) with a, b : Int. -/
structure ZSqrt2 where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZSqrt2

def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩

/-- Exact order predicate x >= 0 for x = a + b*sqrt(2) in R. -/
def nonneg (x : ZSqrt2) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ 2 * x.b * x.b ≤ x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a ≤ 2 * x.b * x.b)

def pos (x : ZSqrt2) : Prop :=
  (0 < x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ 0 < x.b) ∨
  (0 < x.a ∧ x.b < 0 ∧ 2 * x.b * x.b < x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a < 2 * x.b * x.b)

def le (x y : ZSqrt2) : Prop := nonneg (sub y x)
def lt (x y : ZSqrt2) : Prop := pos (sub y x)

/-- Exact threshold inequality: 1 + sqrt(2) < 3 (strict separation of LVB and Eberhard phases). -/
theorem one_plus_sqrt2_lt_three : lt ⟨1, 1⟩ ⟨3, 0⟩ := by
  unfold lt pos sub
  dsimp only
  right; right; left
  decide

/-- Exact threshold inequality: 2*sqrt(2) < 3 (Tsirelson bound < 3). -/
theorem two_sqrt2_lt_three : lt ⟨0, 2⟩ ⟨3, 0⟩ := by
  unfold lt pos sub
  dsimp only
  right; right; left
  decide

/-- Exact threshold identity: (1 + sqrt(2)) * (sqrt(2) - 1) = 1. -/
theorem critical_reciprocal_identity : mul ⟨1, 1⟩ ⟨-1, 1⟩ = ofInt 1 := by
  decide

/-- Exact threshold scaling: for any integers N and D representing tau_A + tau_B = N / D,
    D*(1 + sqrt(2)) <= N in Z[sqrt(2)] iff N - D - D*sqrt(2) >= 0. -/
theorem lvb_threshold_iff_le (N D : Int) :
    le ⟨D, D⟩ ⟨N, 0⟩ ↔ nonneg ⟨N - D, -D⟩ := by
  unfold le sub
  simp

/-- Exact strict positivity of the LVB violation margin (sqrt(2) + 1 - tau_A - tau_B)/2
    iff tau_A + tau_B < 1 + sqrt(2). -/
theorem lvb_violation_iff_lt (N D : Int) :
    lt ⟨N, 0⟩ ⟨D, D⟩ ↔ pos ⟨D - N, D⟩ := by
  unfold lt sub
  simp

/-- Exact rational benchmark: tau_A = tau_B = 5/4 (eta = 80%) strictly exceeds
    the LVB threshold (1 + sqrt(2))/2, i.e., 2*(5/4) = 5/2 > 1 + sqrt(2). -/
theorem eighty_percent_above_lvb : lt ⟨2, 2⟩ ⟨5, 0⟩ := by
  unfold lt pos sub
  dsimp only
  right; right; left
  decide

/-- Exact rational benchmark: tau_A = tau_B = 11/10 (eta = 90.9%) strictly lies
    below the LVB threshold (1 + sqrt(2))/2, i.e., 2*(11/10) = 11/5 < 1 + sqrt(2). -/
theorem ninetyone_percent_below_lvb : lt ⟨11, 0⟩ ⟨5, 5⟩ := by
  unfold lt pos sub
  dsimp only
  right; right; right
  decide

end ZSqrt2

/-! ## Section 3: Exact 4-Parameter Generalized Tilted CHSH Local-Bound Averaging (Theorem 3) -/

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  split <;> omega

theorem iabs_le_of_bounds (x M : Int) (h1 : -M ≤ x) (h2 : x ≤ M) : iabs x ≤ M := by
  unfold iabs
  split <;> omega

/-- Value of the 4-parameter generalized tilted CHSH functional (scaled by D >= 0)
    at Bob's deterministic assignment (y0, y1) in {-1, +1}^2. -/
def detValScaled (D a0 a1 b0 b1 y0 y1 : Int) : Int :=
  iabs (D * y0 + D * y1 + a0) + iabs (D * y0 - D * y1 + a1) + b0 * y0 + b1 * y1

def localBound4Scaled (D a0 a1 b0 b1 : Int) : Int :=
  max (max (detValScaled D a0 a1 b0 b1 1 1) (detValScaled D a0 a1 b0 b1 (-1) (-1)))
      (max (detValScaled D a0 a1 b0 b1 1 (-1)) (detValScaled D a0 a1 b0 b1 (-1) 1))

/-- Theorem 3 averaging lemma (general rational scaling D >= 0):
    For ALL a0, a1, b0, b1 : Int and D >= 0:
      2*D + |a0| <= L_D,  2*D + |a1| <= L_D,  |a0| + |a1| <= L_D. -/
theorem four_param_local_bound_averaging_scaled (D a0 a1 b0 b1 : Int) (_hD : 0 ≤ D) :
    2 * D + iabs a0 ≤ localBound4Scaled D a0 a1 b0 b1 ∧
    2 * D + iabs a1 ≤ localBound4Scaled D a0 a1 b0 b1 ∧
    iabs a0 + iabs a1 ≤ localBound4Scaled D a0 a1 b0 b1 := by
  have h1 : detValScaled D a0 a1 b0 b1 1 1 + detValScaled D a0 a1 b0 b1 (-1) (-1) ≤
      2 * localBound4Scaled D a0 a1 b0 b1 := by
    unfold localBound4Scaled; omega
  have h2 : detValScaled D a0 a1 b0 b1 1 (-1) + detValScaled D a0 a1 b0 b1 (-1) 1 ≤
      2 * localBound4Scaled D a0 a1 b0 b1 := by
    unfold localBound4Scaled; omega
  unfold detValScaled at h1 h2
  have h_a0_4D : 2 * D + 2 * D ≤ iabs (2 * D + a0) + iabs (-2 * D + a0) := by
    unfold iabs; split <;> split <;> omega
  have h_a0_2a0 : 2 * iabs a0 ≤ iabs (2 * D + a0) + iabs (-2 * D + a0) := by
    unfold iabs; split <;> split <;> split <;> omega
  have h_a1_4D : 2 * D + 2 * D ≤ iabs (2 * D + a1) + iabs (-2 * D + a1) := by
    unfold iabs; split <;> split <;> omega
  have h_a1_2a1 : 2 * iabs a1 ≤ iabs (2 * D + a1) + iabs (-2 * D + a1) := by
    unfold iabs; split <;> split <;> split <;> omega
  have h1' : iabs (2 * D + a0) + iabs (-2 * D + a0) + 2 * iabs a1 ≤
      2 * localBound4Scaled D a0 a1 b0 b1 := by
    have e1 : D * 1 + D * 1 + a0 = 2 * D + a0 := by omega
    have e2 : D * 1 - D * 1 + a1 = a1 := by omega
    have e3 : D * (-1) + D * (-1) + a0 = -2 * D + a0 := by omega
    have e4 : D * (-1) - D * (-1) + a1 = a1 := by omega
    rw [e1, e2, e3, e4] at h1
    omega
  have h2' : iabs (2 * D + a1) + iabs (-2 * D + a1) + 2 * iabs a0 ≤
      2 * localBound4Scaled D a0 a1 b0 b1 := by
    have e1 : D * 1 + D * (-1) + a0 = a0 := by omega
    have e2 : D * 1 - D * (-1) + a1 = 2 * D + a1 := by omega
    have e3 : D * (-1) + D * 1 + a0 = a0 := by omega
    have e4 : D * (-1) - D * 1 + a1 = -2 * D + a1 := by omega
    rw [e1, e2, e3, e4] at h2
    omega
  exact ⟨by omega, by omega, by omega⟩

/-! ## Section 4: Odd-Even Block Convexity & Exact Minkowski Shrinkage (Theorem 1) -/

/-- Exact integer-scaled odd-even block convexity:
    for ANY dimension d >= 1, ANY even rank 2*k <= d of the noncommuting sector P_gen,
    and ANY M >= L (generic upper bound >= local bound):
      (2*k)*M + (d - 2*k)*L <= (2*(d/2))*M + (d - 2*(d/2))*L. -/
theorem odd_even_block_convexity (d k : Nat) (M L : Int)
    (hk : 2 * k ≤ d) (hML : L ≤ M) :
    2 * (k : Int) * M + ((d - 2 * k : Nat) : Int) * L ≤
      2 * ((d / 2 : Nat) : Int) * M + ((d - 2 * (d / 2) : Nat) : Int) * L := by
  have h1 : ((d - 2 * k : Nat) : Int) = (d : Int) - 2 * (k : Int) := by omega
  have h2 : ((d - 2 * (d / 2) : Nat) : Int) = (d : Int) - 2 * ((d / 2 : Nat) : Int) := by omega
  have h3 : ((d / 2 - k : Nat) : Int) = ((d / 2 : Nat) : Int) - (k : Int) := by omega
  have hnonneg : 0 ≤ (2 * ((d / 2 - k : Nat) : Int)) * (M - L) := by
    have ha : 0 ≤ (2 * ((d / 2 - k : Nat) : Int)) := by omega
    have hb : 0 ≤ M - L := by omega
    exact Int.mul_nonneg ha hb
  rw [h3] at hnonneg
  rw [h1, h2]
  have e : ∀ (x y z m l : Int),
      (2 * y * m + (x - 2 * y) * l) - (2 * z * m + (x - 2 * z) * l) =
      2 * (y - z) * (m - l) := by
    intro x y z m l
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_assoc 2 y m, Int.mul_assoc 2 y l, Int.mul_assoc 2 z m, Int.mul_assoc 2 z l]
    omega
  have hdiff := e (d : Int) ((d / 2 : Nat) : Int) (k : Int) M L
  omega

theorem even_dim_no_shrinkage (m : Nat) : 2 * ((2 * m) / 2) = 2 * m := by
  omega

theorem odd_dim_exact_shrinkage (m : Nat) : 2 * ((2 * m + 1) / 2) = 2 * m := by
  omega

/-! ## Section 5: Exact Algebraic Equivalence Between Tilted CH and Tilted CHSH -/

theorem tilted_ch_to_chsh_identity
    (D tA tB x0 x1 y0 y1 e00 e01 e10 e11 : Int) :
    D * ((1 + x0 + y0 + e00) + (1 + x0 + y1 + e01) + (1 + x1 + y0 + e10) - (1 + x1 + y1 + e11))
      - tA * (2 + 2 * x0) - tB * (2 + 2 * y0)
    = D * (e00 + e01 + e10 - e11) + 2 * (D - tA) * x0 + 2 * (D - tB) * y0
      + (2 * D - 2 * tA - 2 * tB) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
  have a1 : 2 * D * x0 = 2 * (D * x0) := Int.mul_assoc 2 D x0
  have a2 : 2 * tA * x0 = 2 * (tA * x0) := Int.mul_assoc 2 tA x0
  have a3 : 2 * D * y0 = 2 * (D * y0) := Int.mul_assoc 2 D y0
  have a4 : 2 * tB * y0 = 2 * (tB * y0) := Int.mul_assoc 2 tB y0
  have a5 : tA * (2 * x0) = 2 * (tA * x0) := by
    rw [← Int.mul_assoc, Int.mul_comm tA 2, Int.mul_assoc]
  have a6 : tB * (2 * y0) = 2 * (tB * y0) := by
    rw [← Int.mul_assoc, Int.mul_comm tB 2, Int.mul_assoc]
  rw [a1, a2, a3, a4, a5, a6]
  omega

/-! ## Section 6: Exact Rational Eberhard Non-Maximally-Entangled Violation (Theorem 4) -/

theorem rational_eberhard_algebraic_identity (p q D tA tB : Int) :
    let p4 := p * p * p * p
    let q2 := q * q
    let p2 := p * p
    D * (p4 * (q2 + p2) + p4 * q2 + p4 * q2 - 0) - tA * p4 * (q2 + p2) - tB * p4 * (q2 + p2)
    = p4 * (D * (3 * q2 + p2) - (tA + tB) * (q2 + p2)) := by
  intro p4 q2 p2
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_zero]
  have e1 : p4 * (D * (3 * q2)) = 3 * (D * (p4 * q2)) := by
    rw [← Int.mul_assoc, Int.mul_comm p4 D, Int.mul_assoc D p4 (3 * q2)]
    rw [← Int.mul_assoc p4 3 q2, Int.mul_comm p4 3, Int.mul_assoc 3 p4 q2]
    rw [← Int.mul_assoc D 3 (p4 * q2), Int.mul_comm D 3, Int.mul_assoc 3 D (p4 * q2)]
  have e2 : p4 * (D * p2) = D * (p4 * p2) := by
    rw [← Int.mul_assoc, Int.mul_comm p4 D, Int.mul_assoc]
  have e3 : p4 * (tA * q2) = tA * p4 * q2 := by
    rw [← Int.mul_assoc, Int.mul_comm p4 tA]
  have e4 : p4 * (tA * p2) = tA * p4 * p2 := by
    rw [← Int.mul_assoc, Int.mul_comm p4 tA]
  have e5 : p4 * (tB * q2) = tB * p4 * q2 := by
    rw [← Int.mul_assoc, Int.mul_comm p4 tB]
  have e6 : p4 * (tB * p2) = tB * p4 * p2 := by
    rw [← Int.mul_assoc, Int.mul_comm p4 tB]
  rw [e1, e2, e3, e4, e5, e6]
  omega

theorem rational_eberhard_strictly_positive (p q D tA tB : Int)
    (hp : 0 < p)
    (hthresh : (tA + tB) * (q * q + p * p) < D * (3 * (q * q) + p * p)) :
    0 < (p * p * p * p) * (D * (3 * (q * q) + p * p) - (tA + tB) * (q * q + p * p)) := by
  have hp2 : 0 < p * p := Int.mul_pos hp hp
  have hp4 : 0 < p * p * p * p := by
    have h1 : p * p * p * p = (p * p) * (p * p) := by
      rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc p p p]
    rw [h1]
    exact Int.mul_pos hp2 hp2
  have hmargin : 0 < D * (3 * (q * q) + p * p) - (tA + tB) * (q * q + p * p) := by omega
  exact Int.mul_pos hp4 hmargin

/-! ## Section 7: Exact No-Signaling Conic Saturation (Theorem 4, Phase III) -/

theorem nosignaling_conic_saturation
    (D tA tB p00 p01 p10 p11 pA0 pB0 : Int)
    (hD : 0 < D)
    (htA : D ≤ tA)
    (htB : D ≤ tB)
    (hsum : 3 * D ≤ tA + tB)
    (h00A : p00 ≤ pA0)
    (h00B : p00 ≤ pB0)
    (h01A : p01 ≤ pA0)
    (h10B : p10 ≤ pB0)
    (h11 : 0 ≤ p11)
    (hpA0 : 0 ≤ pA0)
    (hpB0 : 0 ≤ pB0) :
    D * (p00 + p01 + p10 - p11) - tA * pA0 - tB * pB0 ≤ 0 := by
  let lam := min D (tA - D)
  have hlam_ge : 0 ≤ lam := by dsimp [lam]; omega
  have hA_coeff : D + lam ≤ tA := by dsimp [lam]; omega
  have hB_coeff : 2 * D - lam ≤ tB := by dsimp [lam]; omega
  have h1 : lam * p00 ≤ lam * pA0 := Int.mul_le_mul_of_nonneg_left h00A hlam_ge
  have h2 : (D - lam) * p00 ≤ (D - lam) * pB0 := Int.mul_le_mul_of_nonneg_left h00B (by dsimp [lam]; omega)
  have h3 : D * p01 ≤ D * pA0 := Int.mul_le_mul_of_nonneg_left h01A (by omega)
  have h4 : D * p10 ≤ D * pB0 := Int.mul_le_mul_of_nonneg_left h10B (by omega)
  have h5 : 0 ≤ D * p11 := Int.mul_nonneg (by omega) h11
  have h6 : (D + lam) * pA0 ≤ tA * pA0 := Int.mul_le_mul_of_nonneg_right hA_coeff hpA0
  have h7 : (2 * D - lam) * pB0 ≤ tB * pB0 := Int.mul_le_mul_of_nonneg_right hB_coeff hpB0
  have e_split : D * p00 = lam * p00 + (D - lam) * p00 := by
    rw [Int.sub_mul]; omega
  have e_A : lam * pA0 + D * pA0 = (D + lam) * pA0 := by
    rw [Int.add_mul]; omega
  have e_B : (D - lam) * pB0 + D * pB0 = (2 * D - lam) * pB0 := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc 2 D pB0]; omega
  have e_lhs : D * (p00 + p01 + p10 - p11) = D * p00 + D * p01 + D * p10 - D * p11 := by
    simp only [Int.mul_add, Int.mul_sub]
  omega

/-! ## Section 8: Proposition 5 Quartic Inequality & Step-2 Midpoint Spectral Approximation -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have h2 : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at h2
    exact h2

theorem prop5_quartic_identity (t D : Int) :
    let t2 := t * t
    let D2 := D * D
    let t4 := t2 * t2
    let D4 := D2 * D2
    (32 * D4 - 16 * t2 * D2 + t4) * (32 * D4 - 16 * t2 * D2 + t4)
      - 1024 * (D4 * D2) * (D2 - t2)
    = t4 * (320 * D4 - 32 * t2 * D2 + t4) := by
  intro t2 D2 t4 D4
  have h1 : (32 * D4 - 16 * t2 * D2 + t4) * (32 * D4 - 16 * t2 * D2 + t4) =
      1024 * (D4 * D4) - 1024 * (t2 * (D4 * D2)) + 320 * (t4 * D4)
      - 32 * (t4 * (t2 * D2)) + t4 * t4 := by
    have e_t2D2 : (t2 * D2) * (t2 * D2) = t4 * D4 := by
      dsimp [t4, D4]
      rw [Int.mul_assoc t2 D2 (t2 * D2), ← Int.mul_assoc D2 t2 D2, Int.mul_comm D2 t2]
      rw [Int.mul_assoc t2 D2 D2, ← Int.mul_assoc t2 t2 (D2 * D2)]
    have e_D4t2D2 : D4 * (t2 * D2) = t2 * (D4 * D2) := by
      rw [← Int.mul_assoc, Int.mul_comm D4 t2, Int.mul_assoc]
    have e_t2D2t4 : (t2 * D2) * t4 = t4 * (t2 * D2) := Int.mul_comm _ _
    have e_D4t4 : D4 * t4 = t4 * D4 := Int.mul_comm _ _
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have a1 : 32 * D4 * (32 * D4) = 1024 * (D4 * D4) := by
      rw [Int.mul_assoc 32 D4 (32 * D4), ← Int.mul_assoc D4 32 D4, Int.mul_comm D4 32,
          Int.mul_assoc 32 D4 D4, ← Int.mul_assoc 32 32 (D4 * D4)]; rfl
    have a2 : 32 * D4 * (16 * t2 * D2) = 512 * (t2 * (D4 * D2)) := by
      rw [Int.mul_assoc 16 t2 D2, Int.mul_assoc 32 D4 (16 * (t2 * D2)),
          ← Int.mul_assoc D4 16 (t2 * D2), Int.mul_comm D4 16,
          Int.mul_assoc 16 D4 (t2 * D2), ← Int.mul_assoc 32 16 (D4 * (t2 * D2)), e_D4t2D2]; rfl
    have a3 : 16 * t2 * D2 * (32 * D4) = 512 * (t2 * (D4 * D2)) := by
      rw [Int.mul_comm (16 * t2 * D2) (32 * D4), a2]
    have a4 : 16 * t2 * D2 * (16 * t2 * D2) = 256 * (t4 * D4) := by
      rw [Int.mul_assoc 16 t2 D2, Int.mul_assoc 16 (t2 * D2) (16 * (t2 * D2)),
          ← Int.mul_assoc (t2 * D2) 16 (t2 * D2), Int.mul_comm (t2 * D2) 16,
          Int.mul_assoc 16 (t2 * D2) (t2 * D2), ← Int.mul_assoc 16 16 ((t2 * D2) * (t2 * D2)), e_t2D2]; rfl
    have a5 : 32 * D4 * t4 = 32 * (t4 * D4) := by rw [Int.mul_assoc, e_D4t4]
    have a6 : t4 * (32 * D4) = 32 * (t4 * D4) := by rw [Int.mul_comm, a5]
    have a7 : 16 * t2 * D2 * t4 = 16 * (t4 * (t2 * D2)) := by
      rw [Int.mul_assoc 16 t2 D2, Int.mul_assoc 16 (t2 * D2) t4, e_t2D2t4]
    have a8 : t4 * (16 * t2 * D2) = 16 * (t4 * (t2 * D2)) := by rw [Int.mul_comm, a7]
    rw [a1, a2, a3, a4, a5, a6, a7, a8]
    omega
  have h2 : 1024 * (D4 * D2) * (D2 - t2) = 1024 * (D4 * D4) - 1024 * (t2 * (D4 * D2)) := by
    rw [Int.mul_sub, Int.mul_assoc 1024 (D4 * D2) D2, Int.mul_assoc D4 D2 D2]
    have e1 : D4 * (D2 * D2) = D4 * D4 := rfl
    have e2 : 1024 * (D4 * D2) * t2 = 1024 * (t2 * (D4 * D2)) := by
      rw [Int.mul_assoc, Int.mul_comm (D4 * D2) t2]
    rw [e1, e2]
  have h3 : t4 * (320 * D4 - 32 * t2 * D2 + t4) =
      320 * (t4 * D4) - 32 * (t4 * (t2 * D2)) + t4 * t4 := by
    rw [Int.mul_add, Int.mul_sub]
    have b1 : t4 * (320 * D4) = 320 * (t4 * D4) := by
      rw [← Int.mul_assoc, Int.mul_comm t4 320, Int.mul_assoc]
    have b2 : t4 * (32 * t2 * D2) = 32 * (t4 * (t2 * D2)) := by
      rw [Int.mul_assoc 32 t2 D2, ← Int.mul_assoc, Int.mul_comm t4 32, Int.mul_assoc]
    rw [b1, b2]
  rw [h1, h2, h3]
  omega

theorem prop5_quartic_nonneg (t D : Int) (ht : t * t ≤ D * D) :
    let t2 := t * t
    let D2 := D * D
    let t4 := t2 * t2
    let D4 := D2 * D2
    0 ≤ 32 * D4 - 16 * t2 * D2 + t4 ∧
    1024 * (D4 * D2) * (D2 - t2) ≤
      (32 * D4 - 16 * t2 * D2 + t4) * (32 * D4 - 16 * t2 * D2 + t4) := by
  intro t2 D2 t4 D4
  have ht2_nn : 0 ≤ t2 := int_sq_nonneg t
  have hD2_nn : 0 ≤ D2 := int_sq_nonneg D
  have ht4_nn : 0 ≤ t4 := Int.mul_nonneg ht2_nn ht2_nn
  have hD4_nn : 0 ≤ D4 := Int.mul_nonneg hD2_nn hD2_nn
  have ht2D2_le : t2 * D2 ≤ D4 := Int.mul_le_mul_of_nonneg_right ht hD2_nn
  have e16 : 16 * t2 * D2 = 16 * (t2 * D2) := Int.mul_assoc 16 t2 D2
  have e32 : 32 * t2 * D2 = 32 * (t2 * D2) := Int.mul_assoc 32 t2 D2
  constructor
  · rw [e16]; omega
  · have hid := prop5_quartic_identity t D
    dsimp only at hid
    have hfac : 0 ≤ 320 * D4 - 32 * t2 * D2 + t4 := by
      rw [e32]; omega
    have hprod : 0 ≤ t4 * (320 * D4 - 32 * t2 * D2 + t4) := Int.mul_nonneg ht4_nn hfac
    have hsub : 0 ≤ (32 * D4 - 16 * t2 * D2 + t4) * (32 * D4 - 16 * t2 * D2 + t4) -
        1024 * (D4 * D2) * (D2 - t2) := by
      rw [hid]; exact hprod
    omega

/-- Step 2 explicit O(1/N) spectral-threshold involution approximation:
    For ANY N >= 1, D > 0, and -D <= x <= D (representing lambda = x/D in [-1, 1]),
    the midpoint sign-sum S_N(x, D) := sum_{k=0}^{N-1} sgn(N*x - D*(2k + 1 - N))
    satisfies |N*x - D * S_N(x, D)| <= D. -/
def stepSign (z : Int) : Int := if 0 ≤ z then 1 else -1

def midpointSumAux (N : Nat) (x D : Int) : Nat → Int
  | 0 => 0
  | k + 1 => midpointSumAux N x D k + stepSign ((N : Int) * x - D * (2 * (k : Int) + 1 - (N : Int)))

private def countCross (N : Nat) (x D : Int) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if D * (2 * (k : Int) + 1 - (N : Int)) ≤ (N : Int) * x
    then countCross N x D k + 1
    else countCross N x D k

private theorem countCross_le (N : Nat) (x D : Int) (j : Nat) :
    countCross N x D j ≤ j := by
  induction j with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    unfold countCross
    split <;> omega

private theorem countCross_monotone_spec (N : Nat) (x D : Int) (hD : 0 < D) :
    ∀ j : Nat,
      (∀ k : Nat, k < countCross N x D j → D * (2 * (k : Int) + 1 - (N : Int)) ≤ (N : Int) * x) ∧
      (∀ k : Nat, countCross N x D j ≤ k → k < j → (N : Int) * x < D * (2 * (k : Int) + 1 - (N : Int))) := by
  intro j
  induction j with
  | zero =>
    constructor
    · intro k hk; dsimp [countCross] at hk; omega
    · intro k _ hk2; omega
  | succ j ih =>
    rcases ih with ⟨hlo, hhi⟩
    unfold countCross
    split
    · rename_i hcur
      have h_all_prev : countCross N x D j = j := by
        have hle := countCross_le N x D j
        match Nat.lt_or_eq_of_le hle with
        | Or.inr heq => exact heq
        | Or.inl hlt =>
          have hbad := hhi (countCross N x D j) (Nat.le_refl _) hlt
          have hstep : D * (2 * ((countCross N x D j : Nat) : Int) + 1 - (N : Int)) ≤
              D * (2 * (j : Int) + 1 - (N : Int)) := by
            apply Int.mul_le_mul_of_nonneg_left _ (by omega)
            omega
          omega
      constructor
      · intro k hk
        by_cases hkj : k < j
        · exact hlo k (by omega)
        · have : k = j := by omega
          subst this; exact hcur
      · intro k hk1 hk2
        omega
    · rename_i hnot
      constructor
      · exact hlo
      · intro k hk1 hk2
        by_cases hkj : k < j
        · exact hhi k hk1 hkj
        · have : k = j := by omega
          subst this; omega

theorem spectral_midpoint_approximation (N : Nat) (_hN : 0 < N) (x D : Int)
    (hD : 0 < D) (hx_lo : -D ≤ x) (hx_hi : x ≤ D) :
    iabs ((N : Int) * x - D * midpointSumAux N x D N) ≤ D := by
  let m := countCross N x D N
  have hm_le : m ≤ N := countCross_le N x D N
  have hspec := countCross_monotone_spec N x D hD N
  have hlo : ∀ k : Nat, k < m → D * (2 * (k : Int) + 1 - (N : Int)) ≤ (N : Int) * x := hspec.1
  have hhi_N : ∀ k : Nat, m ≤ k → k < N → (N : Int) * x < D * (2 * (k : Int) + 1 - (N : Int)) := hspec.2
  have hsum_val : ∀ j : Nat, j ≤ N →
      midpointSumAux N x D j = if j ≤ m then (j : Int) else 2 * (m : Int) - (j : Int) := by
    intro j hjN
    induction j with
    | zero => simp [midpointSumAux]
    | succ j ih =>
      unfold midpointSumAux
      rw [ih (by omega)]
      by_cases hjm : j + 1 ≤ m
      · have hge := hlo j (by omega)
        unfold stepSign
        split <;> split <;> omega
      · have hgt : m ≤ j := by omega
        have hlt := hhi_N j hgt (by omega)
        unfold stepSign
        split <;> split <;> omega
  have hS : midpointSumAux N x D N = 2 * (m : Int) - (N : Int) := by
    have h := hsum_val N (Nat.le_refl N)
    split at h <;> omega
  rw [hS]
  have hlower : D * (2 * (m : Int) - (N : Int)) - D ≤ (N : Int) * x := by
    by_cases hm0 : m = 0
    · rw [hm0]
      have hmul : (N : Int) * (-D) ≤ (N : Int) * x :=
        Int.mul_le_mul_of_nonneg_left hx_lo (by omega)
      have e1 : D * (2 * ((0 : Nat) : Int) - (N : Int)) = -(D * (N : Int)) := by
        have ez : 2 * ((0 : Nat) : Int) - (N : Int) = -(N : Int) := by omega
        rw [ez, Int.mul_neg]
      have e2 : (N : Int) * (-D) = -(D * (N : Int)) := by
        rw [Int.mul_neg, Int.mul_comm]
      rw [e1]; omega
    · have hprev := hlo (m - 1) (by omega)
      have e : (2 * ((m - 1 : Nat) : Int) + 1 - (N : Int)) = (2 * (m : Int) - (N : Int)) - 1 := by omega
      rw [e, Int.mul_sub, Int.mul_one] at hprev
      exact hprev
  have hupper : (N : Int) * x ≤ D * (2 * (m : Int) - (N : Int)) + D := by
    by_cases hmN : m = N
    · rw [hmN]
      have hmul : (N : Int) * x ≤ (N : Int) * D :=
        Int.mul_le_mul_of_nonneg_left hx_hi (by omega)
      have e1 : D * (2 * (N : Int) - (N : Int)) = D * (N : Int) := by
        have ez : 2 * (N : Int) - (N : Int) = (N : Int) := by omega
        rw [ez]
      have e2 : (N : Int) * D = D * (N : Int) := Int.mul_comm _ _
      rw [e1]; omega
    · have hnext := hhi_N m (Nat.le_refl m) (by omega)
      have e : 2 * (m : Int) + 1 - (N : Int) = (2 * (m : Int) - (N : Int)) + 1 := by omega
      rw [e, Int.mul_add, Int.mul_one] at hnext
      omega
  exact iabs_le_of_bounds _ _ (by omega) (by omega)

end TiltedCH
