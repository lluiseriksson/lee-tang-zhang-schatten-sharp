/-
  Layer 4: Pure Init-only Lean 4.36.0 formalization of core algebraic identities,
  zero-calculus SOS certificates, quadratic-field reductions, rational enclosures,
  uniqueness lemmas, commuting p=4 barrier certificates, and tight-frame rigidity
  identities for the Lee-Tang-Zhang Schatten p-norm inequality.

  Pure Init-only kernel verification (zero Mathlib imports, constructive,
  -DwarningAsError=true, all axioms <= {propext, Quot.sound}).
-/

namespace LeeTangZhangSharp

/-- Exact element `a + b * sqrt(D)` in the quadratic integer ring `Z[sqrt(D)]`. -/
structure ZQuad (D : Int) where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZQuad

def ofInt {D : Int} (k : Int) : ZQuad D := ⟨k, 0⟩
def add {D : Int} (x y : ZQuad D) : ZQuad D := ⟨x.a + y.a, x.b + y.b⟩
def sub {D : Int} (x y : ZQuad D) : ZQuad D := ⟨x.a - y.a, x.b - y.b⟩
def neg {D : Int} (x : ZQuad D) : ZQuad D := ⟨-x.a, -x.b⟩
def mul {D : Int} (x y : ZQuad D) : ZQuad D :=
  ⟨x.a * y.a + x.b * y.b * D, x.a * y.b + x.b * y.a⟩
def smul {D : Int} (k : Int) (x : ZQuad D) : ZQuad D := ⟨k * x.a, k * x.b⟩
def sq {D : Int} (x : ZQuad D) : ZQuad D := mul x x
def cube {D : Int} (x : ZQuad D) : ZQuad D := mul (sq x) x

/-- Exact strict positivity predicate for `a + b * sqrt(D)` (with `D > 0` non-square). -/
def IsPos {D : Int} (x : ZQuad D) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b ∧ (0 < x.a ∨ 0 < x.b)) ∨
  (0 < x.a ∧ x.b < 0 ∧ x.b * x.b * D < x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a < x.b * x.b * D)

theorem ext {D : Int} {x y : ZQuad D} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  simp only at ha hb
  subst ha
  subst hb
  rfl

end ZQuad

/-! ## Zero-Axiom Constructive Polynomial Reflection for `Int` -/

private theorem int_pow_2 (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_pow_3 (x : Int) : x ^ 3 = x * x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_pow_4 (x : Int) : x ^ 4 = x * x * x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_pow_5 (x : Int) : x ^ 5 = x * x * x * x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_pow_6 (x : Int) : x ^ 6 = x * x * x * x * x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_pow_8 (x : Int) : x ^ 8 = x * x * x * x * x * x * x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_pow_9 (x : Int) : x ^ 9 = x * x * x * x * x * x * x * x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_add_4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc, Int.add_left_comm b c d, ← Int.add_assoc]

private theorem int_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rw [Int.sub_add_cancel, Int.zero_add] at h1
  exact h1

private def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

private theorem eq_zero_of_isZeroInt : ∀ c : Int, isZeroInt c = true → c = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (Nat.succ _), h => by cases h
  | Int.negSucc _, h => by cases h

private def evalPoly1 (cs : List Int) (x : Int) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c + x * evalPoly1 rest x

private def poly1Add : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: poly1Add xs ys

private def poly1Neg : List Int → List Int
  | [] => []
  | c :: cs => (-c) :: poly1Neg cs

private def poly1Sub (xs ys : List Int) : List Int := poly1Add xs (poly1Neg ys)

private def poly1Scale (k : Int) : List Int → List Int
  | [] => []
  | c :: cs => (k * c) :: poly1Scale k cs

private def poly1Mul : List Int → List Int → List Int
  | [], _ => []
  | c :: cs, ys => poly1Add (poly1Scale c ys) (0 :: poly1Mul cs ys)

private theorem evalPoly1_add (xs ys : List Int) (x : Int) :
    evalPoly1 (poly1Add xs ys) x = evalPoly1 xs x + evalPoly1 ys x := by
  induction xs generalizing ys with
  | nil =>
    simp only [poly1Add, evalPoly1, Int.zero_add]
  | cons a as ih =>
    cases ys with
    | nil =>
      simp only [poly1Add, evalPoly1, Int.add_zero]
    | cons b bs =>
      simp only [poly1Add, evalPoly1, ih, Int.mul_add]
      exact int_add_4 a b (x * evalPoly1 as x) (x * evalPoly1 bs x)

private theorem evalPoly1_neg (xs : List Int) (x : Int) :
    evalPoly1 (poly1Neg xs) x = -evalPoly1 xs x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [poly1Neg, evalPoly1, ih, Int.mul_neg, Int.neg_add]

private theorem evalPoly1_sub (xs ys : List Int) (x : Int) :
    evalPoly1 (poly1Sub xs ys) x = evalPoly1 xs x - evalPoly1 ys x := by
  simp only [poly1Sub, evalPoly1_add, evalPoly1_neg, Int.sub_eq_add_neg]

private theorem evalPoly1_scale (k : Int) (xs : List Int) (x : Int) :
    evalPoly1 (poly1Scale k xs) x = k * evalPoly1 xs x := by
  induction xs with
  | nil => simp only [poly1Scale, evalPoly1, Int.mul_zero]
  | cons a as ih =>
    simp only [poly1Scale, evalPoly1, ih, Int.mul_add]
    rw [← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]

private theorem evalPoly1_mul (xs ys : List Int) (x : Int) :
    evalPoly1 (poly1Mul xs ys) x = evalPoly1 xs x * evalPoly1 ys x := by
  induction xs with
  | nil => simp only [poly1Mul, evalPoly1, Int.zero_mul]
  | cons c cs ih =>
    simp only [poly1Mul, evalPoly1_add, evalPoly1_scale, evalPoly1, Int.zero_add, ih,
      Int.add_mul, Int.mul_assoc]

private def allZero1 : List Int → Bool
  | [] => true
  | c :: cs => isZeroInt c && allZero1 cs

private theorem evalPoly1_of_allZero1 (xs : List Int) (h : allZero1 xs = true) (x : Int) :
    evalPoly1 xs x = 0 := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases h1 : isZeroInt c with
    | false => rw [allZero1, h1] at h; cases h
    | true =>
      rw [allZero1, h1] at h
      have hc : c = 0 := eq_zero_of_isZeroInt c h1
      have hcs : evalPoly1 cs x = 0 := ih h
      simp only [evalPoly1, hc, hcs, Int.mul_zero, Int.add_zero]

private def evalPoly2 (cs : List (List Int)) (x y : Int) : Int :=
  match cs with
  | [] => 0
  | p :: rest => evalPoly1 p x + y * evalPoly2 rest x y

private def poly2Add : List (List Int) → List (List Int) → List (List Int)
  | [], ys => ys
  | xs, [] => xs
  | p :: ps, q :: qs => poly1Add p q :: poly2Add ps qs

private def poly2Neg : List (List Int) → List (List Int)
  | [] => []
  | p :: ps => poly1Neg p :: poly2Neg ps

private def poly2Sub (xs ys : List (List Int)) : List (List Int) := poly2Add xs (poly2Neg ys)

private def poly2Scale1 (p : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => poly1Mul p q :: poly2Scale1 p qs

private def poly2Mul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | p :: ps, ys => poly2Add (poly2Scale1 p ys) ([] :: poly2Mul ps ys)

private theorem evalPoly2_add (xs ys : List (List Int)) (x y : Int) :
    evalPoly2 (poly2Add xs ys) x y = evalPoly2 xs x y + evalPoly2 ys x y := by
  induction xs generalizing ys with
  | nil => simp only [poly2Add, evalPoly2, Int.zero_add]
  | cons p ps ih =>
    cases ys with
    | nil => simp only [poly2Add, evalPoly2, Int.add_zero]
    | cons q qs =>
      simp only [poly2Add, evalPoly2, evalPoly1_add, ih, Int.mul_add]
      exact int_add_4 (evalPoly1 p x) (evalPoly1 q x) (y * evalPoly2 ps x y) (y * evalPoly2 qs x y)

private theorem evalPoly2_neg (xs : List (List Int)) (x y : Int) :
    evalPoly2 (poly2Neg xs) x y = -evalPoly2 xs x y := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [poly2Neg, evalPoly2, evalPoly1_neg, ih, Int.mul_neg, Int.neg_add]

private theorem evalPoly2_sub (xs ys : List (List Int)) (x y : Int) :
    evalPoly2 (poly2Sub xs ys) x y = evalPoly2 xs x y - evalPoly2 ys x y := by
  simp only [poly2Sub, evalPoly2_add, evalPoly2_neg, Int.sub_eq_add_neg]

private theorem evalPoly2_scale1 (p : List Int) (xs : List (List Int)) (x y : Int) :
    evalPoly2 (poly2Scale1 p xs) x y = evalPoly1 p x * evalPoly2 xs x y := by
  induction xs with
  | nil => simp only [poly2Scale1, evalPoly2, Int.mul_zero]
  | cons q qs ih =>
    simp only [poly2Scale1, evalPoly2, evalPoly1_mul, ih, Int.mul_add]
    rw [← Int.mul_assoc, Int.mul_comm y (evalPoly1 p x), Int.mul_assoc]

private theorem evalPoly2_mul (xs ys : List (List Int)) (x y : Int) :
    evalPoly2 (poly2Mul xs ys) x y = evalPoly2 xs x y * evalPoly2 ys x y := by
  induction xs with
  | nil => simp only [poly2Mul, evalPoly2, Int.zero_mul]
  | cons p ps ih =>
    simp only [poly2Mul, evalPoly2_add, evalPoly2_scale1, evalPoly2, evalPoly1,
      Int.zero_add, ih, Int.add_mul, Int.mul_assoc]

private def allZero2 : List (List Int) → Bool
  | [] => true
  | p :: ps => allZero1 p && allZero2 ps

private theorem evalPoly2_of_allZero2 (xs : List (List Int)) (h : allZero2 xs = true) (x y : Int) :
    evalPoly2 xs x y = 0 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    cases h1 : allZero1 p with
    | false => rw [allZero2, h1] at h; cases h
    | true =>
      rw [allZero2, h1] at h
      have hp : evalPoly1 p x = 0 := evalPoly1_of_allZero1 p h1 x
      have hps : evalPoly2 ps x y = 0 := ih h
      simp only [evalPoly2, hp, hps, Int.mul_zero, Int.add_zero]

private def p1Const (k : Int) : List Int := [k]
private def p1X : List Int := [0, 1]
private def p1Pow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => poly1Mul (p1Pow p n) p

private theorem evalPoly1_pow (p : List Int) (n : Nat) (x : Int) :
    evalPoly1 (p1Pow p n) x = (evalPoly1 p x) ^ n := by
  induction n with
  | zero => simp [p1Pow, evalPoly1]
  | succ k ih => simp [p1Pow, evalPoly1_mul, ih, Int.pow_succ]

private def p2Const (k : Int) : List (List Int) := [[k]]
private def p2X : List (List Int) := [[0, 1]]
private def p2Y : List (List Int) := [[], [1]]
private def p2Sq (p : List (List Int)) : List (List Int) := poly2Mul p p
private def p2Cube (p : List (List Int)) : List (List Int) := poly2Mul (p2Sq p) p
private def p2Pow (p : List (List Int)) : Nat → List (List Int)
  | 0 => [[1]]
  | n + 1 => poly2Mul (p2Pow p n) p

private theorem evalPoly2_pow (p : List (List Int)) (n : Nat) (x y : Int) :
    evalPoly2 (p2Pow p n) x y = (evalPoly2 p x y) ^ n := by
  induction n with
  | zero => simp [p2Pow, evalPoly2, evalPoly1]
  | succ k ih => simp [p2Pow, evalPoly2_mul, ih, Int.pow_succ]

private theorem evalPoly1_p1X (x : Int) : evalPoly1 p1X x = x := by
  simp [p1X, evalPoly1]

private theorem evalPoly1_p1Const (k x : Int) : evalPoly1 (p1Const k) x = k := by
  simp [p1Const, evalPoly1]

private theorem evalPoly2_p2X (x y : Int) : evalPoly2 p2X x y = x := by
  simp [p2X, evalPoly2, evalPoly1]

private theorem evalPoly2_p2Y (x y : Int) : evalPoly2 p2Y x y = y := by
  simp [p2Y, evalPoly2, evalPoly1]

private theorem evalPoly2_p2Const (k x y : Int) : evalPoly2 (p2Const k) x y = k := by
  simp [p2Const, evalPoly2, evalPoly1]

/-! ## Section 1: Exact Benchmark (d = 2, p = 3/2) Algebra & SOS Certificate -/

/-- Exact factorization of the critical polynomial at `(d, p) = (2, 3/2)` (`x = t^2`). -/
theorem crit_poly_factor (t : Int) :
    2 * t ^ 8 - t ^ 9 - t ^ 5 + t ^ 6 - 2 * t ^ 3 + t ^ 2 =
      -(t ^ 2) * (t - 1) * (t ^ 2 + 1) * (t ^ 4 - t ^ 3 - 2 * t ^ 2 - t + 1) := by
  let t2 := p1Pow p1X 2
  let t3 := p1Pow p1X 3
  let t4 := p1Pow p1X 4
  let t5 := p1Pow p1X 5
  let t6 := p1Pow p1X 6
  let t8 := p1Pow p1X 8
  let t9 := p1Pow p1X 9
  let pL :=
    poly1Add
      (poly1Sub
        (poly1Add
          (poly1Sub (poly1Sub (poly1Mul (p1Const 2) t8) t9) t5)
          t6)
        (poly1Mul (p1Const 2) t3))
      t2
  let pR :=
    poly1Mul
      (poly1Mul
        (poly1Mul (poly1Neg t2) (poly1Sub p1X (p1Const 1)))
        (poly1Add t2 (p1Const 1)))
      (poly1Add
        (poly1Sub (poly1Sub (poly1Sub t4 t3) (poly1Mul (p1Const 2) t2)) p1X)
        (p1Const 1))
  have hzero : allZero1 (poly1Sub pL pR) = true := rfl
  have hev := evalPoly1_of_allZero1 (poly1Sub pL pR) hzero t
  rw [evalPoly1_sub] at hev
  have heq := int_eq_of_sub_eq_zero hev
  simp only [pL, pR, t2, t3, t4, t5, t6, t8, t9,
    evalPoly1_add, evalPoly1_sub, evalPoly1_mul, evalPoly1_neg,
    evalPoly1_pow, evalPoly1_p1X, evalPoly1_p1Const] at heq
  exact heq

/-- In `Z[sqrt(17)]`, `s2 = 2*s* = 1 + sqrt(17)` satisfies `s2^2 = 2*s2 + 16` (`s*^2 = s* + 4`). -/
def s2_17 : ZQuad 17 := ⟨1, 1⟩

theorem s2_17_quad_eq :
    ZQuad.sq s2_17 = ZQuad.add (ZQuad.smul 2 s2_17) (ZQuad.ofInt 16) := by
  decide

/-- Exact `Q[sqrt(17)]` identity: `s*^3 * (s* + 2) / (2 * (s* + 3)^2) = (107 + 51*sqrt(17)) / 256`. -/
theorem benchmark_3_2_quad_reduction :
    ZQuad.smul 256 (ZQuad.mul (ZQuad.cube s2_17) (ZQuad.add s2_17 (ZQuad.ofInt 4))) =
      ZQuad.smul 8 (ZQuad.mul (ZQuad.sq (ZQuad.add s2_17 (ZQuad.ofInt 6))) (⟨107, 51⟩ : ZQuad 17)) := by
  decide

/-- All five SOS coefficients in `(s - 2)^k` for `(107+51*sqrt(17))*(s^3-3s+2)^2 - 256*s^3*(s^3-3s)`
    are strictly positive in `Z[sqrt(17)]`. -/
def sos17_c4 : ZQuad 17 := ⟨-149, 51⟩
def sos17_c3 : ZQuad 17 := ⟨-474, 310⟩
def sos17_c2 : ZQuad 17 := ⟨147, 795⟩
def sos17_c1 : ZQuad 17 := ⟨1656, 952⟩
def sos17_c0 : ZQuad 17 := ⟨1328, 432⟩

theorem sos17_c4_pos : ZQuad.IsPos sos17_c4 := by right; right; decide
theorem sos17_c3_pos : ZQuad.IsPos sos17_c3 := by right; right; decide
theorem sos17_c2_pos : ZQuad.IsPos sos17_c2 := by left; decide
theorem sos17_c1_pos : ZQuad.IsPos sos17_c1 := by left; decide
theorem sos17_c0_pos : ZQuad.IsPos sos17_c0 := by left; decide

/-- Universal zero-calculus SOS identity for ALL rational `s = 2 + u / D >= 2` (`D > 0, u >= 0`):
    constructive proof verified in `< 1s` via staged bivariate reflection. -/
theorem benchmark_3_2_sos_universal (u D : Int) :
    let S := 2 * D + u
    let P1 := S ^ 3 - 3 * D ^ 2 * S + 2 * D ^ 3
    let P2 := S ^ 3 * (S ^ 3 - 3 * D ^ 2 * S)
    let lhs : ZQuad 17 :=
      ZQuad.sub (ZQuad.smul (4 * P1 ^ 2) ⟨107, 51⟩) (ZQuad.ofInt (1024 * P2))
    let diff : ZQuad 17 := ⟨2 * S - D, -D⟩
    let quot : ZQuad 17 :=
      ZQuad.add
        (ZQuad.add
          (ZQuad.add
            (ZQuad.add (ZQuad.smul (u ^ 4) sos17_c4) (ZQuad.smul (D * u ^ 3) sos17_c3))
            (ZQuad.smul (D ^ 2 * u ^ 2) sos17_c2))
          (ZQuad.smul (D ^ 3 * u) sos17_c1))
        (ZQuad.smul (D ^ 4) sos17_c0)
    lhs = ZQuad.mul (ZQuad.sq diff) quot := by
  -- Step 1: flat expanded forms for S^3, P1, P2_factor, diff^2 (each degree <= 3, instant rfl!)
  let pS := poly2Add (poly2Mul (p2Const 2) p2Y) p2X
  let pS3_lit : List (List Int) := [[0, 0, 0, 1], [0, 0, 6], [0, 12], [8]]
  let pP1_lit : List (List Int) := [[0, 0, 0, 1], [0, 0, 6], [0, 9], [4]]
  let pP2b_lit : List (List Int) := [[0, 0, 0, 1], [0, 0, 6], [0, 9], [2]]
  let pSqA_lit : List (List Int) := [[0, 0, 4], [0, 12], [26]]
  let pSqB_lit : List (List Int) := [[], [0, -4], [-6]]
  have hS3z : allZero2 (poly2Sub (p2Pow pS 3) pS3_lit) = true := rfl
  have hP1z : allZero2 (poly2Sub
      (poly2Add (poly2Sub pS3_lit (poly2Mul (poly2Mul (p2Const 3) (p2Pow p2Y 2)) pS))
                (poly2Mul (p2Const 2) (p2Pow p2Y 3))) pP1_lit) = true := rfl
  have hP2bz : allZero2 (poly2Sub
      (poly2Sub pS3_lit (poly2Mul (poly2Mul (p2Const 3) (p2Pow p2Y 2)) pS)) pP2b_lit) = true := rfl
  let pDa := poly2Sub (poly2Mul (p2Const 2) pS) p2Y
  let pDb := poly2Neg p2Y
  have hSqAz : allZero2 (poly2Sub
      (poly2Add (poly2Mul pDa pDa) (poly2Mul (poly2Mul pDb pDb) (p2Const 17))) pSqA_lit) = true := rfl
  have hSqBz : allZero2 (poly2Sub
      (poly2Add (poly2Mul pDa pDb) (poly2Mul pDb pDa)) pSqB_lit) = true := rfl
  have hS3 : (2 * D + u) ^ 3 = evalPoly2 pS3_lit u D := by
    have h := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hS3z u D)
    simp only [pS, evalPoly2_add, evalPoly2_mul, evalPoly2_pow,
      evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at h
    exact h
  have hP1 : (2 * D + u) ^ 3 - 3 * D ^ 2 * (2 * D + u) + 2 * D ^ 3 = evalPoly2 pP1_lit u D := by
    rw [hS3]
    have h := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hP1z u D)
    simp only [pS, evalPoly2_add, evalPoly2_sub, evalPoly2_mul, evalPoly2_pow,
      evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at h
    exact h
  have hP2b : (2 * D + u) ^ 3 - 3 * D ^ 2 * (2 * D + u) = evalPoly2 pP2b_lit u D := by
    rw [hS3]
    have h := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hP2bz u D)
    simp only [pS, evalPoly2_add, evalPoly2_sub, evalPoly2_mul, evalPoly2_pow,
      evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at h
    exact h
  have hSqA : (2 * (2 * D + u) - D) * (2 * (2 * D + u) - D) + (-D) * (-D) * 17 =
      evalPoly2 pSqA_lit u D := by
    have h := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hSqAz u D)
    simp only [pDa, pDb, pS, evalPoly2_add, evalPoly2_sub, evalPoly2_mul, evalPoly2_neg,
      evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at h
    exact h
  have hSqB : (2 * (2 * D + u) - D) * (-D) + (-D) * (2 * (2 * D + u) - D) =
      evalPoly2 pSqB_lit u D := by
    have h := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hSqBz u D)
    simp only [pDa, pDb, pS, evalPoly2_add, evalPoly2_sub, evalPoly2_mul, evalPoly2_neg,
      evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at h
    exact h
  -- Step 2: flat degree-6 check on pre-expanded literals (instant!)
  let pQ_a : List (List Int) := [[0, 0, 0, 0, -149], [0, 0, 0, -474], [0, 0, 147], [0, 1656], [1328]]
  let pQ_b : List (List Int) := [[0, 0, 0, 0, 51], [0, 0, 0, 310], [0, 0, 795], [0, 952], [432]]
  have hQa : (u ^ 4 * (-149) + D * u ^ 3 * (-474) + D ^ 2 * u ^ 2 * 147 +
      D ^ 3 * u * 1656 + D ^ 4 * 1328) = evalPoly2 pQ_a u D := by
    let pQa_expr :=
      poly2Add
        (poly2Add
          (poly2Add
            (poly2Add (poly2Mul (p2Pow p2X 4) (p2Const (-149)))
                      (poly2Mul (poly2Mul p2Y (p2Pow p2X 3)) (p2Const (-474))))
            (poly2Mul (poly2Mul (p2Pow p2Y 2) (p2Pow p2X 2)) (p2Const 147)))
          (poly2Mul (poly2Mul (p2Pow p2Y 3) p2X) (p2Const 1656)))
        (poly2Mul (p2Pow p2Y 4) (p2Const 1328))
    have hz : allZero2 (poly2Sub pQa_expr pQ_a) = true := rfl
    have h := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hz u D)
    simp only [pQa_expr, evalPoly2_add, evalPoly2_mul, evalPoly2_pow,
      evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at h
    exact h
  have hQb : (u ^ 4 * 51 + D * u ^ 3 * 310 + D ^ 2 * u ^ 2 * 795 +
      D ^ 3 * u * 952 + D ^ 4 * 432) = evalPoly2 pQ_b u D := by
    let pQb_expr :=
      poly2Add
        (poly2Add
          (poly2Add
            (poly2Add (poly2Mul (p2Pow p2X 4) (p2Const 51))
                      (poly2Mul (poly2Mul p2Y (p2Pow p2X 3)) (p2Const 310)))
            (poly2Mul (poly2Mul (p2Pow p2Y 2) (p2Pow p2X 2)) (p2Const 795)))
          (poly2Mul (poly2Mul (p2Pow p2Y 3) p2X) (p2Const 952)))
        (poly2Mul (p2Pow p2Y 4) (p2Const 432))
    have hz : allZero2 (poly2Sub pQb_expr pQ_b) = true := rfl
    have h := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hz u D)
    simp only [pQb_expr, evalPoly2_add, evalPoly2_mul, evalPoly2_pow,
      evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at h
    exact h
  let pLHS_a := poly2Sub (poly2Mul (poly2Mul (p2Const 4) (p2Pow pP1_lit 2)) (p2Const 107))
                         (poly2Mul (p2Const 1024) (poly2Mul pS3_lit pP2b_lit))
  let pLHS_b := poly2Sub (poly2Mul (poly2Mul (p2Const 4) (p2Pow pP1_lit 2)) (p2Const 51))
                         (p2Const 0)
  let pRHS_a := poly2Add (poly2Mul pSqA_lit pQ_a) (poly2Mul (poly2Mul pSqB_lit pQ_b) (p2Const 17))
  let pRHS_b := poly2Add (poly2Mul pSqA_lit pQ_b) (poly2Mul pSqB_lit pQ_a)
  have hza : allZero2 (poly2Sub pLHS_a pRHS_a) = true := rfl
  have hzb : allZero2 (poly2Sub pLHS_b pRHS_b) = true := rfl
  have heva := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hza u D)
  have hevb := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hzb u D)
  simp only [pLHS_a, pRHS_a, evalPoly2_add, evalPoly2_sub, evalPoly2_mul, evalPoly2_pow,
    evalPoly2_p2Const] at heva
  simp only [pLHS_b, pRHS_b, evalPoly2_add, evalPoly2_sub, evalPoly2_mul, evalPoly2_pow,
    evalPoly2_p2Const] at hevb
  apply ZQuad.ext
  · simp only [ZQuad.sub, ZQuad.smul, ZQuad.ofInt, ZQuad.mul, ZQuad.sq, ZQuad.add,
      sos17_c4, sos17_c3, sos17_c2, sos17_c1, sos17_c0]
    rw [hP1, hP2b, hS3, hSqA, hSqB, hQa, hQb]
    exact heva
  · simp only [ZQuad.sub, ZQuad.smul, ZQuad.ofInt, ZQuad.mul, ZQuad.sq, ZQuad.add,
      sos17_c4, sos17_c3, sos17_c2, sos17_c1, sos17_c0]
    rw [hP1, hSqA, hSqB, hQa, hQb]
    exact hevb

/-- Exact 9-digit lower enclosure: `(1036414357 / 10^9)^6 < (107 + 51*sqrt(17)) / 256`. -/
theorem benchmark_3_2_lower_enclosure :
    let lhs := 256 * (1036414357 : Int) ^ 6 - 107 * (10 : Int) ^ 54
    0 < lhs ∧ lhs ^ 2 < 51 ^ 2 * 17 * (10 : Int) ^ 108 := by
  decide

/-- Exact 9-digit upper enclosure: `(107 + 51*sqrt(17)) / 256 < (1036414358 / 10^9)^6`. -/
theorem benchmark_3_2_upper_enclosure :
    let rhs := 256 * (1036414358 : Int) ^ 6 - 107 * (10 : Int) ^ 54
    0 < rhs ∧ 51 ^ 2 * 17 * (10 : Int) ^ 108 < rhs ^ 2 := by
  decide

/-- Strict separation from Zeng-Liu-Ratnavelu's `207/200`: `(207/200)^6 < (107+51*sqrt(17))/256`. -/
theorem benchmark_3_2_beats_207_200 :
    let lhs := 256 * (207 : Int) ^ 6 - 107 * (200 : Int) ^ 6
    0 < lhs ∧ lhs ^ 2 < 51 ^ 2 * 17 * (200 : Int) ^ 12 := by
  decide

/-- Exact root bracket for `u_tz = sqrt(x_tz)` solving `u^3 - 2*u^2 - 1 = 0`. -/
theorem benchmark_3_2_tz_root_bracket :
    let D : Int := 10 ^ 11
    let lo : Int := 220556943040
    let hi : Int := 220556943041
    lo ^ 3 - 2 * D * lo ^ 2 - D ^ 3 < 0 ∧
    0 < hi ^ 3 - 2 * D * hi ^ 2 - D ^ 3 := by
  decide

/-- Strict upper bound `C_TZ(3/2, 2) < 207/200`. -/
theorem benchmark_3_2_tz_below_207_200 :
    let D : Int := 10 ^ 11
    let lo : Int := 220556943040
    let hi : Int := 220556943041
    (200 : Int) ^ 6 * hi ^ 6 * (hi ^ 2 + D ^ 2) ^ 3 <
      (207 : Int) ^ 6 * (lo ^ 3 + D ^ 3) ^ 4 := by
  decide

/-! ## Section 2: All-Dimensional Cubic Theorem (m = 2, p = 3) -/

/-- Exact bivariate numerator factorization of `d/dz log Psi(z, s)` for `m = 2, p = 3`. -/
theorem cubic_dz_numerator_factor (z s : Int) :
    3 * (z + 2) * (z - 1 + 3 * s ^ 2) - (z + 2 * s) * (z - 1 + 3 * s ^ 2) -
      2 * (z + 2 * s) * (z + 2) =
    -6 * (1 - s) * (s * z + 1 + 2 * s - s ^ 2) := by
  let pz2 := poly2Add p2X (p2Const 2)
  let pz2s := poly2Add p2X (poly2Mul (p2Const 2) p2Y)
  let pq := poly2Add (poly2Sub p2X (p2Const 1)) (poly2Mul (p2Const 3) (p2Pow p2Y 2))
  let pL := poly2Sub (poly2Sub (poly2Mul (poly2Mul (p2Const 3) pz2) pq) (poly2Mul pz2s pq))
                     (poly2Mul (poly2Mul (p2Const 2) pz2s) pz2)
  let pR := poly2Mul (poly2Mul (p2Const (-6)) (poly2Sub (p2Const 1) p2Y))
                     (poly2Sub (poly2Add (poly2Add (poly2Mul p2Y p2X) (p2Const 1))
                                         (poly2Mul (p2Const 2) p2Y)) (p2Pow p2Y 2))
  have hz : allZero2 (poly2Sub pL pR) = true := rfl
  have hev := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hz z s)
  simp only [pL, pR, pz2, pz2s, pq,
    evalPoly2_add, evalPoly2_sub, evalPoly2_mul,
    evalPoly2_pow, evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at hev
  exact hev

/-- Positivity of `1 + 2s - s^2 = 2 - (1-s)^2 >= 1 > 0` for all rational `s = N/D` in `[0, 1]`. -/
theorem cubic_quadratic_pos (N D : Int) (hD : 0 < D) (h0 : 0 ≤ N) (h1 : N ≤ D) :
    0 < D ^ 2 + 2 * D * N - N ^ 2 := by
  have hsq : (D - N) * (D - N) ≤ D * D :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  have hid : D * D + 2 * D * N - N * N = 2 * (D * D) - (D - N) * (D - N) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm N D]
    have h2d : 2 * D * N = 2 * (D * N) := Int.mul_assoc 2 D N
    rw [h2d]
    omega
  simp only [int_pow_2]
  omega

/-- Exact `Z[sqrt(5)]` identities for `2*phi = 1 + sqrt(5)` and `s0 = sqrt(5) - 2`. -/
def phi2 : ZQuad 5 := ⟨1, 1⟩
def s0_5 : ZQuad 5 := ⟨-2, 1⟩

theorem golden_cubic_eq :
    ZQuad.cube phi2 = ZQuad.add (ZQuad.smul 8 phi2) (ZQuad.ofInt 8) := by
  decide

theorem golden_s0_eq :
    ZQuad.sub (ZQuad.add (ZQuad.sq s0_5) (ZQuad.smul 4 s0_5)) (ZQuad.ofInt 1) = ZQuad.ofInt 0 := by
  decide

/-- Exact `Z[sqrt(5)]` identity proving `Psi(2, s0)^2 = 2*(1+s0)^3/(1+3*s0^2)^2 = (11+5*sqrt(5))/8`. -/
theorem cubic_golden_value_identity :
    ZQuad.smul 16 (ZQuad.cube (ZQuad.add (ZQuad.ofInt 1) s0_5)) =
      ZQuad.mul (ZQuad.sq (ZQuad.add (ZQuad.ofInt 1) (ZQuad.smul 3 (ZQuad.sq s0_5)))) (⟨11, 5⟩ : ZQuad 5) := by
  decide

/-- Universal zero-calculus SOS identity for ALL rational `s = N / D >= 0` (`m = 2, p = 3`):
    constructive proof via bivariate polynomial reflection. -/
theorem cubic_golden_sos_universal (N D : Int) :
    let lhs : ZQuad 5 :=
      ZQuad.sub (ZQuad.smul ((D ^ 2 + 3 * N ^ 2) ^ 2) ⟨11, 5⟩) (ZQuad.ofInt (16 * D * (D + N) ^ 3))
    let diff : ZQuad 5 := ⟨N + 2 * D, -D⟩
    let quot : ZQuad 5 :=
      ZQuad.add
        (ZQuad.add (ZQuad.smul (N ^ 2) ⟨99, 45⟩) (ZQuad.smul (D * N) ⟨38, 18⟩))
        (ZQuad.smul (D ^ 2) ⟨55, 25⟩)
    lhs = ZQuad.mul (ZQuad.sq diff) quot := by
  let pB := poly2Add (p2Pow p2Y 2) (poly2Mul (p2Const 3) (p2Pow p2X 2))
  let pLHS_a := poly2Sub (poly2Mul (p2Pow pB 2) (p2Const 11))
                         (poly2Mul (poly2Mul (p2Const 16) p2Y) (p2Pow (poly2Add p2Y p2X) 3))
  let pLHS_b := poly2Sub (poly2Mul (p2Pow pB 2) (p2Const 5)) (p2Const 0)
  let pDa := poly2Add p2X (poly2Mul (p2Const 2) p2Y)
  let pDb := poly2Neg p2Y
  let pSq_a := poly2Add (poly2Mul pDa pDa) (poly2Mul (poly2Mul pDb pDb) (p2Const 5))
  let pSq_b := poly2Add (poly2Mul pDa pDb) (poly2Mul pDb pDa)
  let pQ_a := poly2Add (poly2Add (poly2Mul (p2Pow p2X 2) (p2Const 99))
                                 (poly2Mul (poly2Mul p2Y p2X) (p2Const 38)))
                       (poly2Mul (p2Pow p2Y 2) (p2Const 55))
  let pQ_b := poly2Add (poly2Add (poly2Mul (p2Pow p2X 2) (p2Const 45))
                                 (poly2Mul (poly2Mul p2Y p2X) (p2Const 18)))
                       (poly2Mul (p2Pow p2Y 2) (p2Const 25))
  let pRHS_a := poly2Add (poly2Mul pSq_a pQ_a) (poly2Mul (poly2Mul pSq_b pQ_b) (p2Const 5))
  let pRHS_b := poly2Add (poly2Mul pSq_a pQ_b) (poly2Mul pSq_b pQ_a)
  have hza : allZero2 (poly2Sub pLHS_a pRHS_a) = true := rfl
  have hzb : allZero2 (poly2Sub pLHS_b pRHS_b) = true := rfl
  have heva := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hza N D)
  have hevb := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hzb N D)
  simp only [pLHS_a, pRHS_a, pSq_a, pSq_b, pQ_a, pQ_b, pDa, pDb, pB,
    evalPoly2_add, evalPoly2_sub, evalPoly2_mul, evalPoly2_neg,
    evalPoly2_pow, evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at heva
  simp only [pLHS_b, pRHS_b, pSq_a, pSq_b, pQ_a, pQ_b, pDa, pDb, pB,
    evalPoly2_add, evalPoly2_sub, evalPoly2_mul, evalPoly2_neg,
    evalPoly2_pow, evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at hevb
  apply ZQuad.ext
  · simp only [ZQuad.sub, ZQuad.smul, ZQuad.ofInt, ZQuad.mul, ZQuad.sq, ZQuad.add]
    exact heva
  · simp only [ZQuad.sub, ZQuad.smul, ZQuad.ofInt, ZQuad.mul, ZQuad.sq, ZQuad.add]
    exact hevb

/-- Exact 9-digit rational enclosure for `c_3(2) = ((11 + 5*sqrt(5)) / 8)^(1/6)`. -/
theorem cubic_c3_enclosure :
    let lo_diff := 8 * (1185258381 : Int) ^ 6 - 11 * (10 : Int) ^ 54
    let hi_diff := 8 * (1185258382 : Int) ^ 6 - 11 * (10 : Int) ^ 54
    0 < lo_diff ∧ lo_diff ^ 2 < 25 * 5 * (10 : Int) ^ 108 ∧
    0 < hi_diff ∧ 25 * 5 * (10 : Int) ^ 108 < hi_diff ^ 2 := by
  decide

/-! ## Section 3: Uniqueness Core Algebraic Lemmas -/

/-- Cleared-denominator identity for `1 + p/(2-p) - 2p = 2*(p-1)^2 / (2-p) > 0` on `1 < p < 2`. -/
theorem uniqueness_slope_identity (p D : Int) :
    (2 * D - p) * D + p * D - 2 * p * (2 * D - p) = 2 * (p - D) ^ 2 := by
  let pL := poly2Sub (poly2Add (poly2Mul (poly2Sub (poly2Mul (p2Const 2) p2Y) p2X) p2Y)
                               (poly2Mul p2X p2Y))
                     (poly2Mul (poly2Mul (p2Const 2) p2X) (poly2Sub (poly2Mul (p2Const 2) p2Y) p2X))
  let pR := poly2Mul (p2Const 2) (p2Pow (poly2Sub p2X p2Y) 2)
  have hz : allZero2 (poly2Sub pL pR) = true := rfl
  have hev := int_eq_of_sub_eq_zero (by rw [← evalPoly2_sub]; exact evalPoly2_of_allZero2 _ hz p D)
  simp only [pL, pR, evalPoly2_add, evalPoly2_sub, evalPoly2_mul,
    evalPoly2_pow, evalPoly2_p2X, evalPoly2_p2Y, evalPoly2_p2Const] at hev
  exact hev

/-- Exact algebraic inequality `(q - 1)^2 < q*(q + 1)` for every rational `q = Q / D > 1`. -/
theorem uniqueness_coth_weight_bound (Q D : Int) (hD : 0 < D) (hQ : D < Q) :
    (Q - D) ^ 2 < Q * (Q + D) := by
  have h1 : Q * (Q + D) - (Q - D) * (Q - D) = 3 * (Q * D) - D * D := by
    rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm D Q]
    omega
  have h2 : D * D < 3 * (Q * D) := by
    have h3 : D < 3 * Q := by omega
    have h4 := Int.mul_lt_mul_of_pos_right h3 hD
    simpa [Int.mul_assoc] using h4
  simp only [int_pow_2]
  omega

/-! ## Section 4: Exact p = 4 Commuting 3x3 Diagonal Barrier Certificates -/

/-- Exact barrier certificate for `p = 5`: `r = 1/2`, `D_lo = 24/100`. -/
theorem p4_barrier_p5 :
    (4 * (24 : Int)) ^ 5 * 33 ^ 2 < (100 : Int) ^ 5 * 32 ^ 2 ∧
    32 * (100 : Int) ^ 5 < 11 * ((124 : Int) ^ 5 + (76 : Int) ^ 5) := by
  decide

/-- Exact barrier certificate for `p = 6`: `r = 1/2`, `D_lo = 245/1000`. -/
theorem p4_barrier_p6 :
    (4 * (245 : Int)) ^ 6 * 65 ^ 2 < (1000 : Int) ^ 6 * 64 ^ 2 ∧
    192 * (1000 : Int) ^ 6 < 65 * ((1245 : Int) ^ 6 + (755 : Int) ^ 6) := by
  decide

/-! ## Section 5: Isotropic-Cone Tight-Frame Rigidity Identities -/

/-- Exact non-equiangular `m = 3, n = 2` tight-frame weights `(2/5, 3/10, 3/10)` and
    phases `cos = (1, -2/3, -2/3)` satisfy zero-centroid balance while being non-equiangular. -/
theorem tight_frame_m3_n2_balance :
    (4 : Int) + 3 + 3 = 10 ∧
    4 * 3 + 3 * (-2) + 3 * (-2) = 0 ∧
    (-2 : Int) * 3 ≠ 2 * (-2) ^ 2 - 9 := by
  decide

end LeeTangZhangSharp

#print axioms LeeTangZhangSharp.crit_poly_factor
#print axioms LeeTangZhangSharp.s2_17_quad_eq
#print axioms LeeTangZhangSharp.benchmark_3_2_quad_reduction
#print axioms LeeTangZhangSharp.sos17_c4_pos
#print axioms LeeTangZhangSharp.sos17_c3_pos
#print axioms LeeTangZhangSharp.sos17_c2_pos
#print axioms LeeTangZhangSharp.sos17_c1_pos
#print axioms LeeTangZhangSharp.sos17_c0_pos
#print axioms LeeTangZhangSharp.benchmark_3_2_sos_universal
#print axioms LeeTangZhangSharp.benchmark_3_2_lower_enclosure
#print axioms LeeTangZhangSharp.benchmark_3_2_upper_enclosure
#print axioms LeeTangZhangSharp.benchmark_3_2_beats_207_200
#print axioms LeeTangZhangSharp.benchmark_3_2_tz_root_bracket
#print axioms LeeTangZhangSharp.benchmark_3_2_tz_below_207_200
#print axioms LeeTangZhangSharp.cubic_dz_numerator_factor
#print axioms LeeTangZhangSharp.cubic_quadratic_pos
#print axioms LeeTangZhangSharp.golden_cubic_eq
#print axioms LeeTangZhangSharp.golden_s0_eq
#print axioms LeeTangZhangSharp.cubic_golden_value_identity
#print axioms LeeTangZhangSharp.cubic_golden_sos_universal
#print axioms LeeTangZhangSharp.cubic_c3_enclosure
#print axioms LeeTangZhangSharp.uniqueness_slope_identity
#print axioms LeeTangZhangSharp.uniqueness_coth_weight_bound
#print axioms LeeTangZhangSharp.p4_barrier_p5
#print axioms LeeTangZhangSharp.p4_barrier_p6
#print axioms LeeTangZhangSharp.tight_frame_m3_n2_balance
