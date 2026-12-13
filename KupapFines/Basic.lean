/-
Exact amounts of an administrative fine, in tax-free minimums.

A fraction is a positive reduced rational `num / den`. Ordering compares
the cross products `a.num * b.den` and `b.num * a.den`. Both denominators
are positive, which `Frac.wf` checks, so the comparison is the usual order
and does not use floating point.

`part = 0` means the article has no numbered `N\.` line before this fine.
A maximum or a ceiling stores only the high end. A rate stores how many
hours or days of unpaid work equal one amount.
-/
namespace KupapFines

structure Frac where
  num : Nat
  den : Nat
deriving Repr, DecidableEq, BEq, Inhabited

def Frac.wf (f : Frac) : Bool :=
  decide (0 < f.num) && decide (0 < f.den) && decide (Nat.gcd f.num f.den = 1)

def Frac.le (a b : Frac) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

def Frac.eq (a b : Frac) : Bool :=
  decide (a.num = b.num) && decide (a.den = b.den)

/-- Both ends are present. A fixed fine has `low = high`. -/
structure Bound where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  low : Frac
  high : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

/-- One end. Used for `штраф до N` and for `не може перевищувати N`. -/
structure Cap where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  high : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

inductive RateBasis
  | hour
  | day
deriving Repr, DecidableEq, BEq, Inhabited

/-- `basisCount` hours or days of unpaid work are replaced by `amount`. -/
structure Rate where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  basis : RateBasis
  basisCount : Nat
  amount : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

theorem Frac.le_refl (a : Frac) : Frac.le a a = true := by
  unfold Frac.le
  exact decide_eq_true (Nat.le_refl (a.num * a.den))

/-- An extra unit in the numerator is a different amount. -/
theorem Frac.eq_false_of_num_ne (a b : Frac) (h : a.num ≠ b.num) :
    Frac.eq a b = false := by
  unfold Frac.eq
  rw [decide_eq_false h]
  rfl

end KupapFines
