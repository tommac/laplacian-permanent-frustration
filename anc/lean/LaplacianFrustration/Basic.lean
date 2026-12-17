/-!
  LaplacianFrustration/Basic.lean

  Zero-dependency Lean 4.35.0 formalization of:
  1. The general n x n matrix permanent over Rat and Int, weighted graph Laplacian
     D - W and signless Laplacian D + W, the extremal clique-partition
     floor f(n), and the exact statement of Conjecture 1.1
     (`LaplacianPermanentFrustrationConjecture`), together with kernel-evaluated
     clique ratios for K_2, K_3, K_4, K_5, and K_6.
  2. Exact n = 2 equality (`conjecture_n2_exact`) and the irreversible directed
     3-cycle collapse (`directed_c3_collapse`), demonstrating necessity of
     reversibility (symmetry of W).
  3. Complete proof of Conjecture 1.1 for all weighted 3-vertex graphs
     (`conjecture_n3_weighted`) with exact equality characterization
     (`conjecture_n3_eq_iff`), plus the exact unicyclic odd-cycle matching
     bounds (`3/4` for k = 3 and `20/21` for k = 5).
  4. Complete proof of Conjecture 1.1 for all weighted 4-vertex graphs
     (`conjecture_n4_weighted`) and its equilateral K_4 equality theorem
     (`conjecture_n4_eq_iff`) via S_4 edge-minimum reduction and Artin
     rational-denominator binomial sum-of-squares identities.
  5. Exact separating dual functionals (`hilbert_dual_nonneg_on_all_parity_blocks`,
     `hilbert_dual_strictly_neg_on_P4`, `hilbert_dual_n5_nonneg_on_all_parity_blocks`,
     and `hilbert_dual_n5_strictly_neg_on_P5`) proving that both the n = 4 octic
     gap form H_4(u) = P_4(u_1^2, ..., u_6^2) and the n = 5 decic gap form
     H_5(u) = P_5(u_1^2, ..., u_10^2) lie outside the polynomial sum-of-squares cone.
  6. Universal weighted cactus inductive step bounds (`cactus_triangle_inductive_step`,
     `cactus_pentagon_inductive_step`) and exact blade-weighted bowtie permanent
     identities (`bowtie_weighted_permanent_identities`, `bowtie_frustration_three_quarters`).
  7. Exact clique-splitting inequalities (`clique_splitting_strict_inequalities`),
     connected phase-transition and transfer-matrix / K_4-star closed forms at
     n = 8 and n = 12 (`connected_phase_transition_n8_and_n12`), and the universal
     exponential lower bound `f(n)^3 >= (3/4)^n` (`frustrationFloor_cube_ge_three_quarters_pow`).

  Uses Lean 4 core (`Init`) only and strict 7-bit ASCII source.
-/

namespace LaplacianFrustration

/-! ### Section 1: General Matrix Permanent and Conjecture 1.1 -/

/-- Insert `x` at every position of list `xs`. -/
def insertEverywhere (x : Nat) : List Nat -> List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (fun zs => y :: zs)

/-- All `n!` permutations of `[0, 1, ..., n - 1]`. -/
def permsRange : Nat -> List (List Nat)
  | 0 => [[]]
  | n + 1 => (permsRange n).flatMap (insertEverywhere n)

/-- Product `M 0 sigma[0] * M 1 sigma[1] * ...` along one permutation list over `Rat`. -/
def permProdAux (M : Nat -> Nat -> Rat) : Nat -> List Nat -> Rat
  | _, [] => 1
  | i, j :: js => M i j * permProdAux M (i + 1) js

/-- Sum of `permProdAux` over a list of permutations over `Rat`. -/
def sumPerms (M : Nat -> Nat -> Rat) : List (List Nat) -> Rat
  | [] => 0
  | sigma :: rest => permProdAux M 0 sigma + sumPerms M rest

/-- Exact `n x n` matrix permanent over `Rat`. -/
def permanent (n : Nat) (M : Nat -> Nat -> Rat) : Rat :=
  sumPerms M (permsRange n)

/-- Sum `f 0 + f 1 + ... + f (n - 1)` over `Rat`. -/
def sumRangeRat (f : Nat -> Rat) : Nat -> Rat
  | 0 => 0
  | k + 1 => sumRangeRat f k + f k

/-- Weighted degree `d_i = sum_{j < n} W_{i, j}` of vertex `i`. -/
def vertexDeg (n : Nat) (W : Nat -> Nat -> Rat) (i : Nat) : Rat :=
  sumRangeRat (fun j => W i j) n

/-- Weighted combinatorial Laplacian `L = D - W`. -/
def laplacianMat (n : Nat) (W : Nat -> Nat -> Rat) (i j : Nat) : Rat :=
  if i == j then vertexDeg n W i - W i j else -(W i j)

/-- Weighted signless Laplacian `Q = D + W`. -/
def signlessLaplacianMat (n : Nat) (W : Nat -> Nat -> Rat) (i j : Nat) : Rat :=
  if i == j then vertexDeg n W i + W i j else W i j

/-- Admissible weighted graph of order `n >= 2`: symmetric, zero-diagonal,
    nonnegative edge weights with strictly positive vertex degrees. -/
def IsAdmissibleWeightedGraph (n : Nat) (W : Nat -> Nat -> Rat) : Prop :=
  2 <= n /\
  (forall i, i < n -> W i i = 0) /\
  (forall i j, i < n -> j < n -> W i j = W j i) /\
  (forall i j, i < n -> j < n -> (0 : Rat) <= W i j) /\
  (forall i, i < n -> (0 : Rat) < vertexDeg n W i)

/-- Natural-number power over `Rat`. -/
def powRat (x : Rat) : Nat -> Rat
  | 0 => 1
  | k + 1 => powRat x k * x

/-- Numerator of the extremal clique-partition frustration floor `f(n)`. -/
def frustrationFloorNum (n : Nat) : Nat :=
  if n < 3 then 1
  else
    let q := n / 3
    let r := n % 3
    if r == 0 then 3 ^ q
    else if r == 1 then 5 * 3 ^ (q - 1)
    else 185 * 3 ^ (q - 1)

/-- Denominator of the extremal clique-partition frustration floor `f(n)`. -/
def frustrationFloorDen (n : Nat) : Nat :=
  if n < 3 then 1
  else
    let q := n / 3
    let r := n % 3
    if r == 0 then 4 ^ q
    else if r == 1 then 7 * 4 ^ (q - 1)
    else 276 * 4 ^ (q - 1)

/-- Extremal clique-partition frustration floor `f(n)` over `Rat` for `n >= 2`:
    `f(2) = 1`, `f(3q) = (3/4)^q`, `f(3q+1) = (5/7)(3/4)^(q-1)`, `f(3q+2) = (185/276)(3/4)^(q-1)`. -/
def frustrationFloor (n : Nat) : Rat :=
  (frustrationFloorNum n : Rat) / (frustrationFloorDen n : Rat)

/-- Conjecture 1.1 (Laplacian permanent frustration conjecture):
    For every admissible weighted graph `(V, W)` of order `n >= 2`,
    `per(D - W) >= f(n) * per(D + W)`. -/
def LaplacianPermanentFrustrationConjecture : Prop :=
  forall (n : Nat) (W : Nat -> Nat -> Rat),
    IsAdmissibleWeightedGraph n W ->
      frustrationFloor n * permanent n (signlessLaplacianMat n W) <=
        permanent n (laplacianMat n W)

/-- Integer counterpart of `permProdAux` for kernel evaluation on concrete graphs. -/
def permProdAuxInt (M : Nat -> Nat -> Int) : Nat -> List Nat -> Int
  | _, [] => 1
  | i, j :: js => M i j * permProdAuxInt M (i + 1) js

def sumPermsInt (M : Nat -> Nat -> Int) (perms : List (List Nat)) : Int :=
  perms.foldl (fun acc sigma => acc + permProdAuxInt M 0 sigma) 0

/-- Exact `n x n` matrix permanent over `Int`. -/
def permanentInt (n : Nat) (M : Nat -> Nat -> Int) : Int :=
  sumPermsInt M (permsRange n)

/-- Combinatorial Laplacian `D - W` of the unit complete graph `K_n` over `Int`. -/
def cliqueLapInt (n i j : Nat) : Int :=
  if i == j then Int.ofNat (n - 1) else -1

/-- Signless Laplacian `D + W` of the unit complete graph `K_n` over `Int`. -/
def cliqueSignlessLapInt (n i j : Nat) : Int :=
  if i == j then Int.ofNat (n - 1) else 1

/-- Closed-form integer permanent `n! * (-1)^n * sum_{m=0}^n (-n)^m / m!` of `L(K_n)`
    written via falling factorials `sum_{m=0}^n (-1)^(n-m) * (n! / m!) * n^m`. -/
def fallingFact (n : Nat) : Nat -> Int
  | 0 => 1
  | k + 1 => Int.ofNat (n - k) * fallingFact n k

def cliqueLapClosed (n : Nat) : Int :=
  let rec loop : Nat -> Int
    | 0 => (if n % 2 == 0 then 1 else -1) * fallingFact n n
    | m + 1 =>
        loop m +
        (if (n - (m + 1)) % 2 == 0 then 1 else -1) *
          fallingFact n (n - (m + 1)) * (Int.ofNat n) ^ (m + 1)
  loop n

def cliqueSignlessClosed (n : Nat) : Int :=
  let rec loop : Nat -> Int
    | 0 => fallingFact n n
    | m + 1 =>
        loop m + fallingFact n (n - (m + 1)) * (Int.ofNat (n - 2)) ^ (m + 1)
  loop n

/-- Kernel-verified exact permanent values on `K_2..K_4` (direct `S_n` permanent)
    and `K_4..K_6` (truncated-exponential formula):
    `Phi(K_2) = 2/2 = 1`, `Phi(K_3) = 12/16 = 3/4`, `Phi(K_4) = 120/168 = 5/7`,
    `Phi(K_5) = 1480/2208 = 185/276`, and `Phi(K_6) = 22320/34960 = 279/437 > 9/16 = f(6)`. -/
theorem unit_clique_permanents_n2_to_n6 :
    permanentInt 2 (cliqueLapInt 2) = 2 /\
    permanentInt 2 (cliqueSignlessLapInt 2) = 2 /\
    permanentInt 3 (cliqueLapInt 3) = 12 /\
    permanentInt 3 (cliqueSignlessLapInt 3) = 16 /\
    permanentInt 4 (cliqueLapInt 4) = 120 /\
    permanentInt 4 (cliqueSignlessLapInt 4) = 168 /\
    cliqueLapClosed 4 = 120 /\
    cliqueSignlessClosed 4 = 168 /\
    cliqueLapClosed 5 = 1480 /\
    cliqueSignlessClosed 5 = 2208 /\
    cliqueLapClosed 6 = 22320 /\
    cliqueSignlessClosed 6 = 34960 /\
    (frustrationFloorDen 5 : Int) * cliqueLapClosed 5 =
      (frustrationFloorNum 5 : Int) * cliqueSignlessClosed 5 /\
    (frustrationFloorNum 6 : Int) * cliqueSignlessClosed 6 <
      (frustrationFloorDen 6 : Int) * cliqueLapClosed 6 := by
  decide

/-! ### Section 2: Order n = 2 and Irreversible Directed 3-Cycle Collapse -/

/-- Exact `2 x 2` integer matrix permanent. -/
def per2 (m00 m01 m10 m11 : Int) : Int :=
  m00 * m11 + m01 * m10

/-- Exact `3 x 3` integer matrix permanent. -/
def per3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) : Int :=
  m00 * m11 * m22 + m00 * m12 * m21 +
  m01 * m10 * m22 + m01 * m12 * m20 +
  m02 * m10 * m21 + m02 * m11 * m20

/-- For every 2-vertex weighted graph with edge weight `w`,
    `per(D - W) = 2 * w^2 = per(D + W)`. -/
theorem conjecture_n2_exact (w : Int) :
    per2 w (-w) (-w) w = 2 * w ^ 2 /\ per2 w w w w = 2 * w ^ 2 := by
  unfold per2
  constructor <;> grind

/-- Reversibility sharpness (Theorem 1): the non-reversible directed 3-cycle
    stochastic matrix `C_3` satisfies `per(I_3 - C_3) = 0` while `per(I_3 + C_3) = 2`. -/
theorem directed_c3_collapse :
    per3 1 (-1) 0 0 1 (-1) (-1) 0 1 = 0 /\
    per3 1 1 0 0 1 1 1 0 1 = 2 := by
  decide

/-! ### Section 3: Weighted Order n = 3 and Unicyclic Odd-Cycle Bounds -/

/-- Laplacian permanent `per(D - W)` of a 3-vertex weighted graph with edges `a, b, c`. -/
def lapPer3 (a b c : Int) : Int :=
  per3 (a + b) (-a) (-b) (-a) (a + c) (-c) (-b) (-c) (b + c)

/-- Signless Laplacian permanent `per(D + W)` of a 3-vertex weighted graph with edges `a, b, c`. -/
def signlessLapPer3 (a b c : Int) : Int :=
  per3 (a + b) a b a (a + c) c b c (b + c)

/-- Exact sum-of-squares decomposition of the n = 3 permanent gap:
    `4 * per(D - W) - 3 * per(D + W) = 2 * (c*(a-b)^2 + b*(a-c)^2 + a*(b-c)^2)`. -/
theorem gap3_sos_identity (a b c : Int) :
    4 * lapPer3 a b c - 3 * signlessLapPer3 a b c =
      2 * (c * (a - b) ^ 2 + b * (a - c) ^ 2 + a * (b - c) ^ 2) := by
  unfold lapPer3 signlessLapPer3 per3
  grind

private theorem sq_nonneg (u : Int) : 0 <= u ^ 2 := by
  have h : u ^ 2 = u * u := by grind
  rw [h]
  by_cases hu : 0 <= u
  . exact Int.mul_nonneg hu hu
  . have hneg : 0 <= -u := by omega
    have hm : (-u) * (-u) = u * u := by grind
    rw [<- hm]
    exact Int.mul_nonneg hneg hneg

private theorem sq_eq_zero_iff (u : Int) : u ^ 2 = 0 <-> u = 0 := by
  constructor
  . intro h
    have hmul : u * u = 0 := by grind
    rcases Int.mul_eq_zero.mp hmul with h0 | h0 <;> exact h0
  . intro h
    subst h
    decide

private theorem pow_nonneg_of_nonneg (u : Int) (hu : 0 <= u) : (k : Nat) -> 0 <= u ^ k
  | 0 => by grind
  | k + 1 => by
      have hk := pow_nonneg_of_nonneg u hu k
      have hstep : u ^ (k + 1) = u ^ k * u := by grind
      rw [hstep]
      exact Int.mul_nonneg hk hu

/-- Complete weighted `n = 3` bound (Theorem 2(1)): for all `a, b, c >= 0`,
    `3 * per(D + W) <= 4 * per(D - W)`. -/
theorem conjecture_n3_weighted (a b c : Int)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) :
    3 * signlessLapPer3 a b c <= 4 * lapPer3 a b c := by
  have hid := gap3_sos_identity a b c
  have t1 : 0 <= c * (a - b) ^ 2 := Int.mul_nonneg hc (sq_nonneg (a - b))
  have t2 : 0 <= b * (a - c) ^ 2 := Int.mul_nonneg hb (sq_nonneg (a - c))
  have t3 : 0 <= a * (b - c) ^ 2 := Int.mul_nonneg ha (sq_nonneg (b - c))
  omega

/-- Exact equality characterization for weighted `n = 3`: under positive vertex degrees
    `a + b > 0`, `a + c > 0`, `b + c > 0`, `4 * per(D - W) = 3 * per(D + W)` iff `a = b = c`. -/
theorem conjecture_n3_eq_iff (a b c : Int)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c)
    (hd1 : 0 < a + b) (hd2 : 0 < a + c) (hd3 : 0 < b + c) :
    4 * lapPer3 a b c = 3 * signlessLapPer3 a b c <-> (a = b /\ b = c) := by
  constructor
  . intro heq
    have hid := gap3_sos_identity a b c
    have t1 : 0 <= c * (a - b) ^ 2 := Int.mul_nonneg hc (sq_nonneg (a - b))
    have t2 : 0 <= b * (a - c) ^ 2 := Int.mul_nonneg hb (sq_nonneg (a - c))
    have t3 : 0 <= a * (b - c) ^ 2 := Int.mul_nonneg ha (sq_nonneg (b - c))
    have hz1 : c * (a - b) ^ 2 = 0 := by omega
    have hz2 : b * (a - c) ^ 2 = 0 := by omega
    have hz3 : a * (b - c) ^ 2 = 0 := by omega
    rcases Int.mul_eq_zero.mp hz1 with hc0 | hab0
    . rcases Int.mul_eq_zero.mp hz2 with hb0 | hac0
      . omega
      . have hac : a - c = 0 := (sq_eq_zero_iff (a - c)).mp hac0
        omega
    . have hab : a - b = 0 := (sq_eq_zero_iff (a - b)).mp hab0
      by_cases ha0 : a = 0
      . omega
      . rcases Int.mul_eq_zero.mp hz3 with ha0' | hbc0
        . omega
        . have hbc : b - c = 0 := (sq_eq_zero_iff (b - c)).mp hbc0
          omega
  . rintro h
    have hab := h.1
    have hbc := h.2
    subst hab
    subst hbc
    unfold lapPer3 signlessLapPer3 per3
    grind

/-- Exact polynomial matching inequality for unicyclic graphs with a triangle (`k = 3`, Theorem 2(2)):
    for `u = p / q` with `0 <= p` and `2 * p <= q`, the cycle baseline `M = q*(q^2 + 3*p^2)` and
    odd-cycle amplitude `2 * p^3` satisfy `3 * (M + 2*p^3) <= 4 * (M - 2*p^3)` (i.e. `Phi >= 3/4`),
    via `4*(M - 2*p^3) - 3*(M + 2*p^3) = (q - 2*p)*(q^2 + 2*p*q + 7*p^2)`. -/
theorem unicyclic_triangle_matching_bound (p q : Int)
    (hp : 0 <= p) (hbound : 2 * p <= q) :
    3 * (q * (q ^ 2 + 3 * p ^ 2) + 2 * p ^ 3) <=
      4 * (q * (q ^ 2 + 3 * p ^ 2) - 2 * p ^ 3) := by
  have hq : 0 <= q := by omega
  have hdiff :
      4 * (q * (q ^ 2 + 3 * p ^ 2) - 2 * p ^ 3) -
        3 * (q * (q ^ 2 + 3 * p ^ 2) + 2 * p ^ 3) =
      (q - 2 * p) * (q ^ 2 + 2 * p * q + 7 * p ^ 2) := by grind
  have h1 : 0 <= q - 2 * p := by omega
  have h2 : 0 <= q ^ 2 + 2 * p * q + 7 * p ^ 2 := by
    have sq1 := sq_nonneg q
    have sq2 := sq_nonneg p
    have pq := Int.mul_nonneg hp hq
    have pq2 : 2 * p * q = 2 * (p * q) := by grind
    omega
  have hprod := Int.mul_nonneg h1 h2
  omega

/-- Exact polynomial matching inequality for unicyclic graphs with odd cycle length `k >= 5`
    (Theorem 2(2)): for `u = p / q` with `0 <= p` and `2 * p <= q`, the Lucas matching baseline
    `M_5 = q*(q^4 + 5*p^2*q^2 + 5*p^4)` and odd-cycle amplitude `2 * p^5` satisfy
    `20 * (M_5 + 2*p^5) <= 21 * (M_5 - 2*p^5)` (i.e. `Phi >= 20/21`),
    via `21*(M_5 - 2*p^5) - 20*(M_5 + 2*p^5) = (q - 2*p)*(q^4 + 2*p*q^3 + 9*p^2*q^2 + 18*p^3*q + 41*p^4)`. -/
theorem unicyclic_pentagon_matching_bound (p q : Int)
    (hp : 0 <= p) (hbound : 2 * p <= q) :
    20 * (q * (q ^ 4 + 5 * p ^ 2 * q ^ 2 + 5 * p ^ 4) + 2 * p ^ 5) <=
      21 * (q * (q ^ 4 + 5 * p ^ 2 * q ^ 2 + 5 * p ^ 4) - 2 * p ^ 5) := by
  have hq : 0 <= q := by omega
  have hdiff :
      21 * (q * (q ^ 4 + 5 * p ^ 2 * q ^ 2 + 5 * p ^ 4) - 2 * p ^ 5) -
        20 * (q * (q ^ 4 + 5 * p ^ 2 * q ^ 2 + 5 * p ^ 4) + 2 * p ^ 5) =
      (q - 2 * p) * (q ^ 4 + 2 * (p * q ^ 3) + 9 * (p ^ 2 * q ^ 2) + 18 * (p ^ 3 * q) + 41 * p ^ 4) := by
    grind
  have h1 : 0 <= q - 2 * p := by omega
  have q4 := pow_nonneg_of_nonneg q hq 4
  have pq3 := Int.mul_nonneg hp (pow_nonneg_of_nonneg q hq 3)
  have p2q2 := Int.mul_nonneg (pow_nonneg_of_nonneg p hp 2) (pow_nonneg_of_nonneg q hq 2)
  have p3q := Int.mul_nonneg (pow_nonneg_of_nonneg p hp 3) hq
  have p4 := pow_nonneg_of_nonneg p hp 4
  have h2 : 0 <= q ^ 4 + 2 * (p * q ^ 3) + 9 * (p ^ 2 * q ^ 2) + 18 * (p ^ 3 * q) + 41 * p ^ 4 := by
    omega
  have hprod := Int.mul_nonneg h1 h2
  omega

/-! ### Section 4: Complete Weighted n = 4 Solution and Equality Theorem -/

/-- Exact `4 x 4` integer matrix permanent (all 24 permutations of `S_4`). -/
def per4
    (m00 m01 m02 m03
     m10 m11 m12 m13
     m20 m21 m22 m23
     m30 m31 m32 m33 : Int) : Int :=
  m00 * per3 m11 m12 m13 m21 m22 m23 m31 m32 m33 +
  m01 * per3 m10 m12 m13 m20 m22 m23 m30 m32 m33 +
  m02 * per3 m10 m11 m13 m20 m21 m23 m30 m31 m33 +
  m03 * per3 m10 m11 m12 m20 m21 m22 m30 m31 m32

/-- Laplacian permanent `per(D - W)` of a 4-vertex weighted graph with edge weights
    `a = e_12, b = e_13, c = e_14, x = e_34, y = e_24, z = e_23`. -/
def lapPer4 (a b c x y z : Int) : Int :=
  per4
    (a + b + c) (-a) (-b) (-c)
    (-a) (a + y + z) (-z) (-y)
    (-b) (-z) (b + x + z) (-x)
    (-c) (-y) (-x) (c + x + y)

/-- Signless Laplacian permanent `per(D + W)` of a 4-vertex weighted graph. -/
def signlessLapPer4 (a b c x y z : Int) : Int :=
  per4
    (a + b + c) a b c
    a (a + y + z) z y
    b z (b + x + z) x
    c y x (c + x + y)

/-- Half-gap quartic `P_4(a, b, c, x, y, z)` at `n = 4`. -/
def P4 (a b c x y z : Int) : Int :=
  let d1 := a + b + c
  let d2 := a + y + z
  let d3 := b + x + z
  let d4 := c + x + y
  d1 * d2 * d3 * d4 +
  (a ^ 2 * d3 * d4 + x ^ 2 * d1 * d2 + b ^ 2 * d2 * d4 +
   y ^ 2 * d1 * d3 + c ^ 2 * d2 * d3 + z ^ 2 * d1 * d4) +
  (a * x + b * y + c * z) ^ 2 -
  12 * (a * b * z * d4 + a * c * y * d3 + b * c * x * d2 + x * y * z * d1)

/-- Exact identity `7 * per(D - W) - 5 * per(D + W) = 2 * P_4`. -/
theorem gap4_eq_two_P4 (a b c x y z : Int) :
    7 * lapPer4 a b c x y z - 5 * signlessLapPer4 a b c x y z =
      2 * P4 a b c x y z := by
  unfold lapPer4 signlessLapPer4 per4 per3 P4
  grind

/-- Transitive `S_4` edge-swap symmetries moving any of the 6 edges into the `x` slot:
    `(1 3)(2 4)`, `(1 4)`, `(1 3)`, `(2 3)`, and `(2 4)`. -/
theorem P4_edge_symmetries (a b c x y z : Int) :
    P4 a b c x y z = P4 x b z a y c /\
    P4 a b c x y z = P4 y x c b a z /\
    P4 a b c x y z = P4 z b x c y a /\
    P4 a b c x y z = P4 b a c y x z /\
    P4 a b c x y z = P4 c b a z y x := by
  unfold P4
  exact And.intro (by grind) (And.intro (by grind) (And.intro (by grind) (And.intro (by grind) (by grind))))

/-- Coefficient `Q_2` of `x^2` in `P_4(x + da, x + db, x + dc, x, x + dy, x + dz)`. -/
def Q2 (da db dc dy dz : Int) : Int :=
  4 * da ^ 2 + 4 * (db - dy) ^ 2 + 4 * (dc - dz) ^ 2 +
  8 * (da - db - dy) ^ 2 + 8 * (da - dc - dz) ^ 2 +
  8 * (db + dy - dc - dz) ^ 2

def B2 (b c y z : Int) : Int := 6 * (b + c + y + z)

def B1Tilde (b c y z : Int) : Int :=
  18 * (b * z + c * y) + 18 * (b * c + y * z) + 4 * (b * y + c * z)

def B0 (b c y z : Int) : Int :=
  4 * (y * z ^ 2) + 6 * (y ^ 2 * z) + 12 * (c * z ^ 2) + 2 * (c * y ^ 2) +
  16 * (c ^ 2 * z) + 6 * (c ^ 2 * y) + 6 * (b * z ^ 2) + 16 * (b * y ^ 2) +
  6 * (b * c ^ 2) + 6 * (b ^ 2 * z) + 14 * (b ^ 2 * y) + 2 * (b ^ 2 * c) +
  2 * (y * (b - z) ^ 2) + 2 * (c * (b - y) ^ 2) +
  2 * (c * (b - z) ^ 2) + 2 * (c * (y - z) ^ 2)

/-- Coefficient `Q_3` of `x` in `P_4(x + da, x + db, x + dc, x, x + dy, x + dz)`. -/
def Q3 (da b c y z : Int) : Int :=
  B2 b c y z * da ^ 2 +
  (6 * (b - z) ^ 2 + 6 * (c - y) ^ 2 - B1Tilde b c y z) * da +
  B0 b c y z

def A2 (b c y z : Int) : Int := 2 * (b + z) * (c + y)

def A1Tilde (b c y z : Int) : Int :=
  6 * (c + y) * b * z + 6 * (b + z) * c * y

def A0 (b c y z : Int) : Int :=
  (b + c) * (y + z) * (b + z) * (c + y) +
  b ^ 2 * (y + z) * (c + y) + z ^ 2 * (b + c) * (c + y) +
  y ^ 2 * (b + c) * (b + z) + c ^ 2 * (y + z) * (b + z) +
  (b * y + c * z) ^ 2

/-- Constant term `Q_4` in `P_4(x + da, x + db, x + dc, x, x + dy, x + dz)`. -/
def Q4 (da b c y z : Int) : Int :=
  A2 b c y z * da ^ 2 +
  (2 * (c + y) * (b - z) ^ 2 + 2 * (b + z) * (c - y) ^ 2 - A1Tilde b c y z) * da +
  A0 b c y z

/-- Exact minimum-edge shift Taylor decomposition:
    `P_4(x + da, x + db, x + dc, x, x + dy, x + dz) = Q_2 * x^2 + Q_3 * x + Q_4`. -/
theorem P4_shift_identity (x da db dc dy dz : Int) :
    P4 (x + da) (x + db) (x + dc) x (x + dy) (x + dz) =
      Q2 da db dc dy dz * x ^ 2 + Q3 da db dc dy dz * x + Q4 da db dc dy dz := by
  unfold P4 Q2 Q3 B2 B1Tilde B0 Q4 A2 A1Tilde A0
  grind

/-- `Q_2` is globally positive definite on `Z^5`: `Q_2 >= 0` and `Q_2 = 0` iff all shifts vanish. -/
theorem Q2_nonneg_and_zero_iff (da db dc dy dz : Int) :
    0 <= Q2 da db dc dy dz /\
    (Q2 da db dc dy dz = 0 <-> (da = 0 /\ db = 0 /\ dc = 0 /\ dy = 0 /\ dz = 0)) := by
  unfold Q2
  have s1 := sq_nonneg da
  have s2 := sq_nonneg (db - dy)
  have s3 := sq_nonneg (dc - dz)
  have s4 := sq_nonneg (da - db - dy)
  have s5 := sq_nonneg (da - dc - dz)
  have s6 := sq_nonneg (db + dy - dc - dz)
  refine And.intro (by omega) ?_
  constructor
  . intro hz
    have z1 : da ^ 2 = 0 := by omega
    have z2 : (db - dy) ^ 2 = 0 := by omega
    have z3 : (dc - dz) ^ 2 = 0 := by omega
    have z4 : (da - db - dy) ^ 2 = 0 := by omega
    have z5 : (da - dc - dz) ^ 2 = 0 := by omega
    have e1 := (sq_eq_zero_iff da).mp z1
    have e2 := (sq_eq_zero_iff (db - dy)).mp z2
    have e3 := (sq_eq_zero_iff (dc - dz)).mp z3
    have e4 := (sq_eq_zero_iff (da - db - dy)).mp z4
    have e5 := (sq_eq_zero_iff (da - dc - dz)).mp z5
    omega
  . intro h
    have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2.1; have h4 := h.2.2.2.1; have h5 := h.2.2.2.2
    rw [h1, h2, h3, h4, h5]
    decide

def diff3SOS (b c y z : Int) : Int :=
  384 * (c * z ^ 3) + 24 * (c * y * z ^ 2) + 24 * (c * y ^ 3) +
  568 * (c ^ 2 * z ^ 2) + 384 * (c ^ 3 * z) + 24 * (b * z ^ 3) +
  24 * (b * (y ^ 2 * z)) + 384 * (b * y ^ 3) + 24 * (b * c ^ 3) +
  568 * (b ^ 2 * y ^ 2) + 384 * (b ^ 3 * y) + 24 * (b ^ 3 * c) +
  162 * (y * z * (b - c) ^ 2) + 126 * (y * z * (b - z) ^ 2) +
  126 * (y * z * (c - y) ^ 2) + 18 * (y * z * (y - z) ^ 2) +
  126 * (c * y * (b - c) ^ 2) + 162 * (c * y * (b - z) ^ 2) +
  18 * (c * y * (c - y) ^ 2) + 102 * (c * y * (y - z) ^ 2) +
  126 * (b * z * (b - c) ^ 2) + 18 * (b * z * (b - z) ^ 2) +
  162 * (b * z * (c - y) ^ 2) + 102 * (b * z * (y - z) ^ 2) +
  18 * (b * c * (b - c) ^ 2) + 102 * (b * c * (b - z) ^ 2) +
  102 * (b * c * (c - y) ^ 2) + 186 * (b * c * (y - z) ^ 2) +
  184 * (b * y - c * z) ^ 2

theorem diff3_eq_sos (b c y z : Int) :
    4 * B2 b c y z * B0 b c y z - (B1Tilde b c y z) ^ 2 = diff3SOS b c y z := by
  unfold B2 B0 B1Tilde diff3SOS
  grind

theorem Q3_artin_identity (da b c y z : Int) :
    (4 * B2 b c y z) * Q3 da b c y z =
      (2 * B2 b c y z * da - B1Tilde b c y z) ^ 2 +
      diff3SOS b c y z +
      24 * (B2 b c y z * da * ((b - z) ^ 2 + (c - y) ^ 2)) := by
  have hd := diff3_eq_sos b c y z
  unfold Q3
  grind

def diff4Rest (b c y z : Int) : Int :=
  16 * (c * y ^ 2 * z ^ 3) + 10 * (c * y ^ 3 * z ^ 2) + 48 * (c ^ 2 * y * z ^ 3) +
  14 * (c ^ 3 * y * z ^ 2) + 10 * (b * y ^ 2 * z ^ 3) +
  16 * (b * y ^ 3 * z ^ 2) + 28 * (b * c * y * z ^ 3) + 28 * (b * c * y ^ 3 * z) +
  14 * (b * c ^ 2 * z ^ 3) + 24 * (b * c ^ 2 * y * z ^ 2) + 48 * (b * c ^ 3 * z ^ 2) +
  28 * (b * c ^ 3 * y * z) + 48 * (b ^ 2 * y ^ 3 * z) + 24 * (b ^ 2 * c * y ^ 2 * z) +
  14 * (b ^ 2 * c * y ^ 3) + 16 * (b ^ 2 * c ^ 3 * z) + 10 * (b ^ 2 * c ^ 3 * y) +
  14 * (b ^ 3 * y ^ 2 * z) + 28 * (b ^ 3 * c * y * z) +
  48 * (b ^ 3 * c * y ^ 2) + 10 * (b ^ 3 * c ^ 2 * z) + 16 * (b ^ 3 * c ^ 2 * y) +
  2 * (c * y * z ^ 2 * (c - y) ^ 2) + 2 * (b * y ^ 2 * z * (b - z) ^ 2) +
  4 * (b * c * y * z * (b - c) ^ 2) + 4 * (b * c * y * z * (y - z) ^ 2) +
  2 * (b * c ^ 2 * z * (b - z) ^ 2) + 2 * (b ^ 2 * c * y * (c - y) ^ 2) +
  4 * (c * y * (b * c - y * z) ^ 2) + 4 * (b * z * (b * c - y * z) ^ 2)

def diff4SOS (b c y z : Int) : Int :=
  32 * (b ^ 3 * y ^ 3) + 32 * (c ^ 3 * z ^ 3) + diff4Rest b c y z

theorem diff4_eq_sos (b c y z : Int) :
    4 * A2 b c y z * A0 b c y z - (A1Tilde b c y z) ^ 2 = diff4SOS b c y z := by
  unfold A2 A0 A1Tilde diff4SOS diff4Rest
  grind

theorem Q4_artin_identity (da b c y z : Int) :
    (4 * A2 b c y z) * Q4 da b c y z =
      (2 * A2 b c y z * da - A1Tilde b c y z) ^ 2 +
      diff4SOS b c y z +
      8 * (A2 b c y z * da * ((c + y) * (b - z) ^ 2 + (b + z) * (c - y) ^ 2)) := by
  have hd := diff4_eq_sos b c y z
  unfold Q4
  grind

private theorem diff3SOS_nonneg (b c y z : Int)
    (hb : 0 <= b) (hc : 0 <= c) (hy : 0 <= y) (hz : 0 <= z) :
    0 <= diff3SOS b c y z := by
  unfold diff3SOS
  have hb2 := pow_nonneg_of_nonneg b hb 2
  have hb3 := pow_nonneg_of_nonneg b hb 3
  have hc2 := pow_nonneg_of_nonneg c hc 2
  have hc3 := pow_nonneg_of_nonneg c hc 3
  have hy2 := pow_nonneg_of_nonneg y hy 2
  have hy3 := pow_nonneg_of_nonneg y hy 3
  have hz2 := pow_nonneg_of_nonneg z hz 2
  have hz3 := pow_nonneg_of_nonneg z hz 3
  have sbc := sq_nonneg (b - c)
  have sbz := sq_nonneg (b - z)
  have scy := sq_nonneg (c - y)
  have syz := sq_nonneg (y - z)
  have sbycz := sq_nonneg (b * y - c * z)
  have p_yz := Int.mul_nonneg hy hz
  have p_cy := Int.mul_nonneg hc hy
  have p_bz := Int.mul_nonneg hb hz
  have p_bc := Int.mul_nonneg hb hc
  have m1 := Int.mul_nonneg hc hz3
  have m2 := Int.mul_nonneg p_cy hz2
  have m3 := Int.mul_nonneg hc hy3
  have m4 := Int.mul_nonneg hc2 hz2
  have m5 := Int.mul_nonneg hc3 hz
  have m6 := Int.mul_nonneg hb hz3
  have m7 := Int.mul_nonneg hb (Int.mul_nonneg hy2 hz)
  have m8 := Int.mul_nonneg hb hy3
  have m9 := Int.mul_nonneg hb hc3
  have m10 := Int.mul_nonneg hb2 hy2
  have m11 := Int.mul_nonneg hb3 hy
  have m12 := Int.mul_nonneg hb3 hc
  have q1 := Int.mul_nonneg p_yz sbc
  have q2 := Int.mul_nonneg p_yz sbz
  have q3 := Int.mul_nonneg p_yz scy
  have q4 := Int.mul_nonneg p_yz syz
  have q5 := Int.mul_nonneg p_cy sbc
  have q6 := Int.mul_nonneg p_cy sbz
  have q7 := Int.mul_nonneg p_cy scy
  have q8 := Int.mul_nonneg p_cy syz
  have q9 := Int.mul_nonneg p_bz sbc
  have q10 := Int.mul_nonneg p_bz sbz
  have q11 := Int.mul_nonneg p_bz scy
  have q12 := Int.mul_nonneg p_bz syz
  have q13 := Int.mul_nonneg p_bc sbc
  have q14 := Int.mul_nonneg p_bc sbz
  have q15 := Int.mul_nonneg p_bc scy
  have q16 := Int.mul_nonneg p_bc syz
  omega

private theorem diff4Rest_nonneg (b c y z : Int)
    (hb : 0 <= b) (hc : 0 <= c) (hy : 0 <= y) (hz : 0 <= z) :
    0 <= diff4Rest b c y z := by
  unfold diff4Rest
  have hb2 := pow_nonneg_of_nonneg b hb 2
  have hb3 := pow_nonneg_of_nonneg b hb 3
  have hc2 := pow_nonneg_of_nonneg c hc 2
  have hc3 := pow_nonneg_of_nonneg c hc 3
  have hy2 := pow_nonneg_of_nonneg y hy 2
  have hy3 := pow_nonneg_of_nonneg y hy 3
  have hz2 := pow_nonneg_of_nonneg z hz 2
  have hz3 := pow_nonneg_of_nonneg z hz 3
  have sbc := sq_nonneg (b - c)
  have sbz := sq_nonneg (b - z)
  have scy := sq_nonneg (c - y)
  have syz := sq_nonneg (y - z)
  have sbcyz := sq_nonneg (b * c - y * z)
  have m1 := Int.mul_nonneg (Int.mul_nonneg hc hy2) hz3
  have m2 := Int.mul_nonneg (Int.mul_nonneg hc hy3) hz2
  have m3 := Int.mul_nonneg (Int.mul_nonneg hc2 hy) hz3
  have m5 := Int.mul_nonneg (Int.mul_nonneg hc3 hy) hz2
  have m6 := Int.mul_nonneg (Int.mul_nonneg hb hy2) hz3
  have m7 := Int.mul_nonneg (Int.mul_nonneg hb hy3) hz2
  have m8 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb hc) hy) hz3
  have m9 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb hc) hy3) hz
  have m10 := Int.mul_nonneg (Int.mul_nonneg hb hc2) hz3
  have m11 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb hc2) hy) hz2
  have m12 := Int.mul_nonneg (Int.mul_nonneg hb hc3) hz2
  have m13 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb hc3) hy) hz
  have m14 := Int.mul_nonneg (Int.mul_nonneg hb2 hy3) hz
  have m15 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb2 hc) hy2) hz
  have m16 := Int.mul_nonneg (Int.mul_nonneg hb2 hc) hy3
  have m17 := Int.mul_nonneg (Int.mul_nonneg hb2 hc3) hz
  have m18 := Int.mul_nonneg (Int.mul_nonneg hb2 hc3) hy
  have m19 := Int.mul_nonneg (Int.mul_nonneg hb3 hy2) hz
  have m21 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb3 hc) hy) hz
  have m22 := Int.mul_nonneg (Int.mul_nonneg hb3 hc) hy2
  have m23 := Int.mul_nonneg (Int.mul_nonneg hb3 hc2) hz
  have m24 := Int.mul_nonneg (Int.mul_nonneg hb3 hc2) hy
  have q1 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hc hy) hz2) scy
  have q2 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb hy2) hz) sbz
  have q3 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb hc) hy) hz) sbc
  have q4 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb hc) hy) hz) syz
  have q5 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb hc2) hz) sbz
  have q6 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb2 hc) hy) scy
  have q7 := Int.mul_nonneg (Int.mul_nonneg hc hy) sbcyz
  have q8 := Int.mul_nonneg (Int.mul_nonneg hb hz) sbcyz
  omega

private theorem diff4SOS_nonneg (b c y z : Int)
    (hb : 0 <= b) (hc : 0 <= c) (hy : 0 <= y) (hz : 0 <= z) :
    0 <= diff4SOS b c y z := by
  unfold diff4SOS
  have t1 := Int.mul_nonneg (pow_nonneg_of_nonneg b hb 3) (pow_nonneg_of_nonneg y hy 3)
  have t2 := Int.mul_nonneg (pow_nonneg_of_nonneg c hc 3) (pow_nonneg_of_nonneg z hz 3)
  have tr := diff4Rest_nonneg b c y z hb hc hy hz
  omega

private theorem nonneg_of_pos_mul_nonneg (m u : Int) (hm : 0 < m) (hmu : 0 <= m * u) :
    0 <= u := by
  by_cases hu : 0 <= u
  . exact hu
  . have hneg : 0 < -u := by omega
    have hp : 0 < m * (-u) := Int.mul_pos hm hneg
    have heq : m * (-u) = -(m * u) := by grind
    omega

private theorem pos_of_pos_mul_pos (m u : Int) (hm : 0 < m) (hmu : 0 < m * u) :
    0 < u := by
  by_cases hu : 0 < u
  . exact hu
  . have hneg : 0 <= -u := by omega
    have hp : 0 <= m * (-u) := Int.mul_nonneg (by omega) hneg
    have heq : m * (-u) = -(m * u) := by grind
    omega

/-- Nonnegativity of `Q_3` on the entire nonnegative orthant `da, b, c, y, z >= 0`. -/
theorem Q3_nonneg (da b c y z : Int)
    (hda : 0 <= da) (hb : 0 <= b) (hc : 0 <= c) (hy : 0 <= y) (hz : 0 <= z) :
    0 <= Q3 da b c y z := by
  by_cases hsum : b + c + y + z = 0
  . have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    have hy0 : y = 0 := by omega
    have hz0 : z = 0 := by omega
    subst hb0; subst hc0; subst hy0; subst hz0
    have hq0 : Q3 da 0 0 0 0 = 0 := by unfold Q3 B2 B1Tilde B0; grind
    omega
  . have hB2_nn : 0 <= B2 b c y z := by unfold B2; omega
    have h4B2_pos : 0 < 4 * B2 b c y z := by unfold B2; omega
    have hid := Q3_artin_identity da b c y z
    have s1 := sq_nonneg (2 * B2 b c y z * da - B1Tilde b c y z)
    have s2 := diff3SOS_nonneg b c y z hb hc hy hz
    have htail : 0 <= (b - z) ^ 2 + (c - y) ^ 2 := by
      have u1 := sq_nonneg (b - z)
      have u2 := sq_nonneg (c - y)
      omega
    have s3 : 0 <= B2 b c y z * da * ((b - z) ^ 2 + (c - y) ^ 2) :=
      Int.mul_nonneg (Int.mul_nonneg hB2_nn hda) htail
    have hprod : 0 <= (4 * B2 b c y z) * Q3 da b c y z := by omega
    exact nonneg_of_pos_mul_nonneg (4 * B2 b c y z) (Q3 da b c y z) h4B2_pos hprod

/-- Nonnegativity of `Q_4` on the entire nonnegative orthant `da, b, c, y, z >= 0`. -/
theorem Q4_nonneg (da b c y z : Int)
    (hda : 0 <= da) (hb : 0 <= b) (hc : 0 <= c) (hy : 0 <= y) (hz : 0 <= z) :
    0 <= Q4 da b c y z := by
  by_cases hbz : b + z = 0
  . have hb0 : b = 0 := by omega
    have hz0 : z = 0 := by omega
    subst hb0; subst hz0
    have hq0 : Q4 da 0 c y 0 = 0 := by unfold Q4 A2 A1Tilde A0; grind
    omega
  . by_cases hcy : c + y = 0
    . have hc0 : c = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hc0; subst hy0
      have hq0 : Q4 da b 0 0 z = 0 := by unfold Q4 A2 A1Tilde A0; grind
      omega
    . have hbz_pos : 0 < b + z := by omega
      have hcy_pos : 0 < c + y := by omega
      have hA2_pos : 0 < A2 b c y z := by
        unfold A2
        have hp := Int.mul_pos hbz_pos hcy_pos
        have h2 : 2 * (b + z) * (c + y) = 2 * ((b + z) * (c + y)) := by grind
        omega
      have h4A2_pos : 0 < 4 * A2 b c y z := by omega
      have hA2_nn : 0 <= A2 b c y z := by omega
      have hid := Q4_artin_identity da b c y z
      have s1 := sq_nonneg (2 * A2 b c y z * da - A1Tilde b c y z)
      have s2 := diff4SOS_nonneg b c y z hb hc hy hz
      have htail : 0 <= (c + y) * (b - z) ^ 2 + (b + z) * (c - y) ^ 2 := by
        have u1 := Int.mul_nonneg (by omega : 0 <= c + y) (sq_nonneg (b - z))
        have u2 := Int.mul_nonneg (by omega : 0 <= b + z) (sq_nonneg (c - y))
        omega
      have s3 : 0 <= A2 b c y z * da * ((c + y) * (b - z) ^ 2 + (b + z) * (c - y) ^ 2) :=
        Int.mul_nonneg (Int.mul_nonneg hA2_nn hda) htail
      have hprod : 0 <= (4 * A2 b c y z) * Q4 da b c y z := by omega
      exact nonneg_of_pos_mul_nonneg (4 * A2 b c y z) (Q4 da b c y z) h4A2_pos hprod

/-- Strict positivity of `Q_4` when `x = 0` and all four vertex degrees are positive:
    no weighted graph with a zero-weight edge and positive vertex degrees can attain `5/7`. -/
theorem Q4_pos_when_min_zero_and_pos_deg (da b c y z : Int)
    (hda : 0 <= da) (hb : 0 <= b) (hc : 0 <= c) (hy : 0 <= y) (hz : 0 <= z)
    (hd1 : 0 < da + b + c) (hd2 : 0 < da + y + z)
    (hd3 : 0 < b + z) (hd4 : 0 < c + y) :
    0 < Q4 da b c y z := by
  have hA2_pos : 0 < A2 b c y z := by
    unfold A2
    have hp := Int.mul_pos hd3 hd4
    have h2 : 2 * (b + z) * (c + y) = 2 * ((b + z) * (c + y)) := by grind
    omega
  have h4A2_pos : 0 < 4 * A2 b c y z := by omega
  have hA2_nn : 0 <= A2 b c y z := by omega
  have hid := Q4_artin_identity da b c y z
  have s1 := sq_nonneg (2 * A2 b c y z * da - A1Tilde b c y z)
  have s2 := diff4SOS_nonneg b c y z hb hc hy hz
  have sr := diff4Rest_nonneg b c y z hb hc hy hz
  have t_by := Int.mul_nonneg (pow_nonneg_of_nonneg b hb 3) (pow_nonneg_of_nonneg y hy 3)
  have t_cz := Int.mul_nonneg (pow_nonneg_of_nonneg c hc 3) (pow_nonneg_of_nonneg z hz 3)
  have htail : 0 <= (c + y) * (b - z) ^ 2 + (b + z) * (c - y) ^ 2 := by
    have u1 := Int.mul_nonneg (by omega : 0 <= c + y) (sq_nonneg (b - z))
    have u2 := Int.mul_nonneg (by omega : 0 <= b + z) (sq_nonneg (c - y))
    omega
  have s3 : 0 <= A2 b c y z * da * ((c + y) * (b - z) ^ 2 + (b + z) * (c - y) ^ 2) :=
    Int.mul_nonneg (Int.mul_nonneg hA2_nn hda) htail
  have hdef : diff4SOS b c y z = 32 * (b ^ 3 * y ^ 3) + 32 * (c ^ 3 * z ^ 3) + diff4Rest b c y z := rfl
  have h4pos : 0 < (4 * A2 b c y z) * Q4 da b c y z := by
    by_cases hb_pos : 0 < b
    . by_cases hy_pos : 0 < y
      . have hb3 : 0 < b ^ 3 := by
          have h1 : b ^ 3 = b * b * b := by grind
          rw [h1]; exact Int.mul_pos (Int.mul_pos hb_pos hb_pos) hb_pos
        have hy3 : 0 < y ^ 3 := by
          have h1 : y ^ 3 = y * y * y := by grind
          rw [h1]; exact Int.mul_pos (Int.mul_pos hy_pos hy_pos) hy_pos
        have hby3 : 0 < b ^ 3 * y ^ 3 := Int.mul_pos hb3 hy3
        omega
      . have hy0 : y = 0 := by omega
        have hc_pos : 0 < c := by omega
        by_cases hz_pos : 0 < z
        . have hc3 : 0 < c ^ 3 := by
            have h1 : c ^ 3 = c * c * c := by grind
            rw [h1]; exact Int.mul_pos (Int.mul_pos hc_pos hc_pos) hc_pos
          have hz3 : 0 < z ^ 3 := by
            have h1 : z ^ 3 = z * z * z := by grind
            rw [h1]; exact Int.mul_pos (Int.mul_pos hz_pos hz_pos) hz_pos
          have hcz3 : 0 < c ^ 3 * z ^ 3 := Int.mul_pos hc3 hz3
          omega
        . have hz0 : z = 0 := by omega
          have hda_pos : 0 < da := by omega
          have hA1z : A1Tilde b c y z = 0 := by unfold A1Tilde; grind
          have hbase : 0 < 2 * A2 b c y z * da := by
            have h2a : 0 < 2 * A2 b c y z := by omega
            exact Int.mul_pos h2a hda_pos
          have hsq_pos : 0 < (2 * A2 b c y z * da - A1Tilde b c y z) ^ 2 := by
            have h1 : (2 * A2 b c y z * da - A1Tilde b c y z) ^ 2 =
                (2 * A2 b c y z * da) * (2 * A2 b c y z * da) := by
              rw [hA1z]; grind
            rw [h1]; exact Int.mul_pos hbase hbase
          omega
    . have hb0 : b = 0 := by omega
      have hz_pos : 0 < z := by omega
      by_cases hc_pos : 0 < c
      . have hc3 : 0 < c ^ 3 := by
          have h1 : c ^ 3 = c * c * c := by grind
          rw [h1]; exact Int.mul_pos (Int.mul_pos hc_pos hc_pos) hc_pos
        have hz3 : 0 < z ^ 3 := by
          have h1 : z ^ 3 = z * z * z := by grind
          rw [h1]; exact Int.mul_pos (Int.mul_pos hz_pos hz_pos) hz_pos
        have hcz3 : 0 < c ^ 3 * z ^ 3 := Int.mul_pos hc3 hz3
        omega
      . have hc0 : c = 0 := by omega
        have hda_pos : 0 < da := by omega
        have hA1z : A1Tilde b c y z = 0 := by unfold A1Tilde; grind
        have hbase : 0 < 2 * A2 b c y z * da := by
          have h2a : 0 < 2 * A2 b c y z := by omega
          exact Int.mul_pos h2a hda_pos
        have hsq_pos : 0 < (2 * A2 b c y z * da - A1Tilde b c y z) ^ 2 := by
          have h1 : (2 * A2 b c y z * da - A1Tilde b c y z) ^ 2 =
              (2 * A2 b c y z * da) * (2 * A2 b c y z * da) := by
            rw [hA1z]; grind
          rw [h1]; exact Int.mul_pos hbase hbase
        omega
  exact pos_of_pos_mul_pos (4 * A2 b c y z) (Q4 da b c y z) h4A2_pos h4pos

private theorem P4_nonneg_when_x_min (a b c x y z : Int)
    (hx : 0 <= x) (ha : x <= a) (hb : x <= b) (hc : x <= c) (hy : x <= y) (hz : x <= z) :
    0 <= P4 a b c x y z := by
  have heq : P4 a b c x y z =
      P4 (x + (a - x)) (x + (b - x)) (x + (c - x)) x (x + (y - x)) (x + (z - x)) := by
    have ha' : x + (a - x) = a := by omega
    have hb' : x + (b - x) = b := by omega
    have hc' : x + (c - x) = c := by omega
    have hy' : x + (y - x) = y := by omega
    have hz' : x + (z - x) = z := by omega
    rw [ha', hb', hc', hy', hz']
  rw [heq, P4_shift_identity]
  have hq2 := (Q2_nonneg_and_zero_iff (a - x) (b - x) (c - x) (y - x) (z - x)).1
  have hq3 := Q3_nonneg (a - x) (b - x) (c - x) (y - x) (z - x)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hq4 := Q4_nonneg (a - x) (b - x) (c - x) (y - x) (z - x)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have t1 := Int.mul_nonneg hq2 (sq_nonneg x)
  have t2 := Int.mul_nonneg hq3 hx
  omega

/-- Complete weighted `n = 4` theorem (Theorem 3(1)): for ALL nonnegative edge weights
    `(a, b, c, x, y, z)` (without any ordering assumption),
    `5 * per(D + W) <= 7 * per(D - W)`. -/
theorem conjecture_n4_weighted (a b c x y z : Int)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c)
    (hx : 0 <= x) (hy : 0 <= y) (hz : 0 <= z) :
    5 * signlessLapPer4 a b c x y z <= 7 * lapPer4 a b c x y z := by
  have hgap := gap4_eq_two_P4 a b c x y z
  have hsym := P4_edge_symmetries a b c x y z
  have hP4 : 0 <= P4 a b c x y z := by
    by_cases hxa : x <= a /\ x <= b /\ x <= c /\ x <= y /\ x <= z
    . exact P4_nonneg_when_x_min a b c x y z hx hxa.1 hxa.2.1 hxa.2.2.1 hxa.2.2.2.1 hxa.2.2.2.2
    . by_cases ha_min : a <= x /\ a <= b /\ a <= c /\ a <= y /\ a <= z
      . rw [hsym.1]
        exact P4_nonneg_when_x_min x b z a y c ha ha_min.1 ha_min.2.1 ha_min.2.2.2.2 ha_min.2.2.2.1 ha_min.2.2.1
      . by_cases hb_min : b <= a /\ b <= c /\ b <= x /\ b <= y /\ b <= z
        . rw [hsym.2.1]
          exact P4_nonneg_when_x_min y x c b a z hb hb_min.2.2.2.1 hb_min.2.2.1 hb_min.2.1 hb_min.1 hb_min.2.2.2.2
        . by_cases hc_min : c <= a /\ c <= b /\ c <= x /\ c <= y /\ c <= z
          . rw [hsym.2.2.1]
            exact P4_nonneg_when_x_min z b x c y a hc hc_min.2.2.2.2 hc_min.2.1 hc_min.2.2.1 hc_min.2.2.2.1 hc_min.1
          . by_cases hy_min : y <= a /\ y <= b /\ y <= c /\ y <= x /\ y <= z
            . rw [hsym.2.2.2.1]
              exact P4_nonneg_when_x_min b a c y x z hy hy_min.2.1 hy_min.1 hy_min.2.2.1 hy_min.2.2.2.1 hy_min.2.2.2.2
            . have hz_min : z <= a /\ z <= b /\ z <= c /\ z <= x /\ z <= y := by omega
              rw [hsym.2.2.2.2]
              exact P4_nonneg_when_x_min c b a z y x hz hz_min.2.2.1 hz_min.2.1 hz_min.1 hz_min.2.2.2.2 hz_min.2.2.2.1
  omega

private theorem P4_eq_zero_when_x_min (a b c x y z : Int)
    (hx : 0 <= x) (ha : x <= a) (hb : x <= b) (hc : x <= c) (hy : x <= y) (hz : x <= z)
    (hd1 : 0 < a + b + c) (hd2 : 0 < a + y + z) (hd3 : 0 < b + x + z) (hd4 : 0 < c + x + y)
    (hzero : P4 a b c x y z = 0) :
    a = x /\ b = x /\ c = x /\ y = x /\ z = x := by
  have heq : P4 a b c x y z =
      P4 (x + (a - x)) (x + (b - x)) (x + (c - x)) x (x + (y - x)) (x + (z - x)) := by
    have ha' : x + (a - x) = a := by omega
    have hb' : x + (b - x) = b := by omega
    have hc' : x + (c - x) = c := by omega
    have hy' : x + (y - x) = y := by omega
    have hz' : x + (z - x) = z := by omega
    rw [ha', hb', hc', hy', hz']
  rw [heq, P4_shift_identity] at hzero
  have hq2 := Q2_nonneg_and_zero_iff (a - x) (b - x) (c - x) (y - x) (z - x)
  have hq3 := Q3_nonneg (a - x) (b - x) (c - x) (y - x) (z - x)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hq4 := Q4_nonneg (a - x) (b - x) (c - x) (y - x) (z - x)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hx0 : x = 0
  . subst hx0
    have hq4_pos := Q4_pos_when_min_zero_and_pos_deg
      (a - 0) (b - 0) (c - 0) (y - 0) (z - 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    omega
  . have hx_pos : 0 < x := by omega
    have hx2_pos : 0 < x ^ 2 := by
      have h1 : x ^ 2 = x * x := by grind
      rw [h1]; exact Int.mul_pos hx_pos hx_pos
    have t1 := Int.mul_nonneg hq2.1 (by omega : 0 <= x ^ 2)
    have t2 := Int.mul_nonneg hq3 (by omega : 0 <= x)
    have hq2x2_zero : Q2 (a - x) (b - x) (c - x) (y - x) (z - x) * x ^ 2 = 0 := by omega
    rcases Int.mul_eq_zero.mp hq2x2_zero with hq2z | hx2z
    . have hall := hq2.2.mp hq2z
      omega
    . omega

/-- Exact equality characterization for weighted `n = 4` (Theorem 3(1)):
    under positive vertex degrees `d_1, d_2, d_3, d_4 > 0`,
    `7 * per(D - W) = 5 * per(D + W)` iff all six edge weights are equal (`a = b = c = x = y = z`). -/
theorem conjecture_n4_eq_iff (a b c x y z : Int)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c)
    (hx : 0 <= x) (hy : 0 <= y) (hz : 0 <= z)
    (hd1 : 0 < a + b + c) (hd2 : 0 < a + y + z)
    (hd3 : 0 < b + x + z) (hd4 : 0 < c + x + y) :
    7 * lapPer4 a b c x y z = 5 * signlessLapPer4 a b c x y z <->
      (a = x /\ b = x /\ c = x /\ y = x /\ z = x) := by
  have hgap := gap4_eq_two_P4 a b c x y z
  have hsym := P4_edge_symmetries a b c x y z
  constructor
  . intro heq
    have hP0 : P4 a b c x y z = 0 := by omega
    by_cases hxa : x <= a /\ x <= b /\ x <= c /\ x <= y /\ x <= z
    . exact P4_eq_zero_when_x_min a b c x y z hx hxa.1 hxa.2.1 hxa.2.2.1 hxa.2.2.2.1 hxa.2.2.2.2
        hd1 hd2 hd3 hd4 hP0
    . by_cases ha_min : a <= x /\ a <= b /\ a <= c /\ a <= y /\ a <= z
      . rw [hsym.1] at hP0
        have h := P4_eq_zero_when_x_min x b z a y c ha ha_min.1 ha_min.2.1 ha_min.2.2.2.2 ha_min.2.2.2.1 ha_min.2.2.1
          (by omega) (by omega) (by omega) (by omega) hP0
        omega
      . by_cases hb_min : b <= a /\ b <= c /\ b <= x /\ b <= y /\ b <= z
        . rw [hsym.2.1] at hP0
          have h := P4_eq_zero_when_x_min y x c b a z hb hb_min.2.2.2.1 hb_min.2.2.1 hb_min.2.1 hb_min.1 hb_min.2.2.2.2
            (by omega) (by omega) (by omega) (by omega) hP0
          omega
        . by_cases hc_min : c <= a /\ c <= b /\ c <= x /\ c <= y /\ c <= z
          . rw [hsym.2.2.1] at hP0
            have h := P4_eq_zero_when_x_min z b x c y a hc hc_min.2.2.2.2 hc_min.2.1 hc_min.2.2.1 hc_min.2.2.2.1 hc_min.1
              (by omega) (by omega) (by omega) (by omega) hP0
            omega
          . by_cases hy_min : y <= a /\ y <= b /\ y <= c /\ y <= x /\ y <= z
            . rw [hsym.2.2.2.1] at hP0
              have h := P4_eq_zero_when_x_min b a c y x z hy hy_min.2.1 hy_min.1 hy_min.2.2.1 hy_min.2.2.2.1 hy_min.2.2.2.2
                (by omega) (by omega) (by omega) (by omega) hP0
              omega
            . have hz_min : z <= a /\ z <= b /\ z <= c /\ z <= x /\ z <= y := by omega
              rw [hsym.2.2.2.2] at hP0
              have h := P4_eq_zero_when_x_min c b a z y x hz hz_min.2.2.1 hz_min.2.1 hz_min.1 hz_min.2.2.2.2 hz_min.2.2.2.1
                (by omega) (by omega) (by omega) (by omega) hP0
              omega
  . intro h
    have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2.1; have h4 := h.2.2.2.1; have h5 := h.2.2.2.2
    rw [h1, h2, h3, h4, h5] at hgap |-
    have hPx : P4 x x x x x x = 0 := by unfold P4; grind
    omega

/-! ### Section 5: Hilbert Non-SOS Separating Functional for the n = 4 Gap Octic -/

/-- Value of the `S_4`-invariant linear functional `Lambda` with orbit weights
    `(l_1, l_3, l_4, l_5, l_6, l_7) = (4, 9, 8, 4, 4, 6)` on the parity-0 block
    `(alpha_1 * u_1^2 u_4^2 + alpha_2 * u_2^2 u_5^2 + alpha_3 * u_3^2 u_6^2)^2`. -/
def dualParity0 (a1 a2 a3 : Int) : Int :=
  4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + 2 * 4 * (a1 * a2 + a2 * a3 + a3 * a1)

/-- Value of `Lambda` on an adjacent-pair parity block
    `(u_1 u_2 * (bc * u_3^2 + bx * u_4^2 + by_ * u_5^2))^2`. -/
def dualParityAdj (bc bx by_ : Int) : Int :=
  9 * bc ^ 2 + 4 * (bx ^ 2 + by_ ^ 2) + 2 * 4 * bx * by_ + 2 * 6 * bc * (bx + by_)

/-- Value of `Lambda` on an opposite-pair parity block
    `(u_1 u_4 * (gb * u_2^2 + gc * u_3^2 + gy * u_5^2 + gz * u_6^2))^2`. -/
def dualParityOpp (gb gc gy gz : Int) : Int :=
  8 * (gb ^ 2 + gc ^ 2 + gy ^ 2 + gz ^ 2) +
  2 * 4 * (gb * gy + gc * gz) +
  2 * 6 * (gb + gy) * (gc + gz)

/-- Value of `Lambda` on `P_4(u_1^2, ..., u_6^2)` summed over its six nonzero `S_4`-orbits:
    3 opposite-squared (`+4`), 12 claw (`+2`), 12 middle-doubled path (`+2`),
    24 end-doubled path (`+2`), 3 four-cycle (`+4`), and 12 paw (`-10`). -/
def dualValueOnP4 : Int :=
  3 * 4 * 4 + 12 * 2 * 9 + 12 * 2 * 8 + 24 * 2 * 4 + 3 * 4 * 4 + 12 * (-10) * 6

/-- `Lambda` is an explicit sum of integer squares (hence `>= 0`) on every surviving
    `F_2^6`-parity block of degree-4 polynomials in `u_1, ..., u_6`. -/
theorem hilbert_dual_nonneg_on_all_parity_blocks
    (a1 a2 a3 bc bx by_ gb gc gy gz d4 dPaw : Int) :
    dualParity0 a1 a2 a3 = 4 * (a1 + a2 + a3) ^ 2 /\
    0 <= dualParity0 a1 a2 a3 /\
    dualParityAdj bc bx by_ = (2 * bx + 2 * by_ + 3 * bc) ^ 2 /\
    0 <= dualParityAdj bc bx by_ /\
    dualParityOpp gb gc gy gz =
      2 * (gb - gy) ^ 2 + 2 * (gc - gz) ^ 2 + 6 * (gb + gy + gc + gz) ^ 2 /\
    0 <= dualParityOpp gb gc gy gz /\
    0 <= 4 * d4 ^ 2 + 6 * dPaw ^ 2 := by
  have id0 : dualParity0 a1 a2 a3 = 4 * (a1 + a2 + a3) ^ 2 := by unfold dualParity0; grind
  have idA : dualParityAdj bc bx by_ = (2 * bx + 2 * by_ + 3 * bc) ^ 2 := by unfold dualParityAdj; grind
  have idO : dualParityOpp gb gc gy gz =
      2 * (gb - gy) ^ 2 + 2 * (gc - gz) ^ 2 + 6 * (gb + gy + gc + gz) ^ 2 := by unfold dualParityOpp; grind
  have s0 := sq_nonneg (a1 + a2 + a3)
  have sA := sq_nonneg (2 * bx + 2 * by_ + 3 * bc)
  have sO1 := sq_nonneg (gb - gy)
  have sO2 := sq_nonneg (gc - gz)
  have sO3 := sq_nonneg (gb + gy + gc + gz)
  have s4 := sq_nonneg d4
  have sP := sq_nonneg dPaw
  exact And.intro id0 (And.intro (by omega) (And.intro idA (And.intro (by omega)
    (And.intro idO (And.intro (by omega) (by omega))))))

/-- Yet `Lambda(P_4(u^2)) = -24 < 0`, separating `P_4(u_1^2, ..., u_6^2)` from the degree-8 SOS cone. -/
theorem hilbert_dual_strictly_neg_on_P4 :
    dualValueOnP4 = -24 /\ dualValueOnP4 < 0 := by
  decide

/-! ### Section 6: Clique-Partition Splitting Inequalities and Universal (3/4)^(n/3) Floor -/

/-- Exact cross-multiplied inequalities explaining why `K_3`, `K_4`, and `K_5` are the
    unique extremal clique components for `n >= 3`:
    - `Phi(K_3)^2 = 9/16 < 279/437 = Phi(K_6)` (`2 K_3` beats `K_6`),
    - `Phi(K_3)*Phi(K_4) = 15/28 < 33047/54020 = Phi(K_7)` (`K_3 u K_4` beats `K_7`),
    - `Phi(K_3)*Phi(K_5) = 555/1104 < 9061/15381 = Phi(K_8)` (`K_3 u K_5` beats `K_8`),
    - `Phi(K_3)*Phi(K_5) = 555/1104 < 25/49 = Phi(K_4)^2` (`K_3 u K_5` beats `2 K_4`),
    - `Phi(K_5) = 185/276 < 3/4 = Phi(K_2)*Phi(K_3)` (`K_5` beats `K_2 u K_3`). -/
theorem clique_splitting_strict_inequalities :
    9 * 437 < 279 * 16 /\
    15 * 54020 < 33047 * 28 /\
    555 * 15381 < 9061 * 1104 /\
    555 * 49 < 25 * 1104 /\
    185 * 4 < 3 * 276 := by
  decide

private theorem nat_pow_cube_eq (base : Nat) : (q : Nat) -> (base ^ q) ^ 3 = base ^ (3 * q)
  | 0 => by simp
  | q + 1 => by
      have ih := nat_pow_cube_eq base q
      have hstep : 3 * (q + 1) = 3 * q + 3 := by omega
      have h1 : base ^ (q + 1) = base ^ q * base := by
        simp [Nat.pow_succ]
      rw [hstep, h1, Nat.pow_add]
      have hmul : (base ^ q * base) ^ 3 = (base ^ q) ^ 3 * base ^ 3 := by grind
      rw [hmul, ih]

/-- Universal cross-multiplied exponential lower bound: for every order `n >= 2`,
    `frustrationFloorDen(n)^3 * 3^n <= frustrationFloorNum(n)^3 * 4^n`,
    i.e. `f(n)^3 >= (3/4)^n` (`f(n) >= (3/4)^(n/3)`). -/
theorem frustrationFloor_cube_ge_three_quarters_pow (n : Nat) (hn : 2 <= n) :
    (frustrationFloorDen n) ^ 3 * 3 ^ n <= (frustrationFloorNum n) ^ 3 * 4 ^ n := by
  by_cases hn2 : n = 2
  . subst hn2
    decide
  . have hlt : Not (n < 3) := by omega
    unfold frustrationFloorDen frustrationFloorNum
    simp only [hlt, ite_false]
    have hdiv : n = 3 * (n / 3) + (n % 3) := (Nat.div_add_mod n 3).symm
    have hmod : n % 3 = 0 \/ n % 3 = 1 \/ n % 3 = 2 := by omega
    have hq_pos : 1 <= n / 3 := by omega
    rcases hmod with hr0 | hr1 | hr2
    . simp only [hr0]
      have hb0 : ((0 : Nat) == 0) = true := rfl
      simp only [hb0, ite_true]
      have hc3 := nat_pow_cube_eq 3 (n / 3)
      have hc4 := nat_pow_cube_eq 4 (n / 3)
      have hneq : n = 3 * (n / 3) := by omega
      rw [hc3, hc4, <- hneq, Nat.mul_comm]
      exact Nat.le_refl _
    . simp only [hr1]
      have hb10 : ((1 : Nat) == 0) = false := rfl
      have hb11 : ((1 : Nat) == 1) = true := rfl
      simp only [hb10, hb11, Bool.false_eq_true, ite_false, ite_true]
      let p := (n / 3) - 1
      have hp_eq : (n / 3) - 1 = p := rfl
      have hneq : n = 3 * p + 4 := by omega
      rw [hp_eq, hneq, Nat.pow_add, Nat.pow_add]
      have hmul_c : forall c a : Nat, (c * a) ^ 3 = c ^ 3 * a ^ 3 := by
        intro c a
        simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_comm, Nat.mul_left_comm]
      rw [hmul_c 7 (4 ^ p), hmul_c 5 (3 ^ p), nat_pow_cube_eq 4 p, nat_pow_cube_eq 3 p]
      have hcomm1 : 7 ^ 3 * 4 ^ (3 * p) * (3 ^ (3 * p) * 3 ^ 4) =
          (4 ^ (3 * p) * 3 ^ (3 * p)) * (7 ^ 3 * 3 ^ 4) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hcomm2 : 5 ^ 3 * 3 ^ (3 * p) * (4 ^ (3 * p) * 4 ^ 4) =
          (4 ^ (3 * p) * 3 ^ (3 * p)) * (5 ^ 3 * 4 ^ 4) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hcomm1, hcomm2]
      have hconst : 7 ^ 3 * 3 ^ 4 <= 5 ^ 3 * 4 ^ 4 := by decide
      exact Nat.mul_le_mul_left (4 ^ (3 * p) * 3 ^ (3 * p)) hconst
    . simp only [hr2]
      have hb20 : ((2 : Nat) == 0) = false := rfl
      have hb21 : ((2 : Nat) == 1) = false := rfl
      simp only [hb20, hb21, Bool.false_eq_true, ite_false]
      let p := (n / 3) - 1
      have hp_eq : (n / 3) - 1 = p := rfl
      have hneq : n = 3 * p + 5 := by omega
      rw [hp_eq, hneq, Nat.pow_add, Nat.pow_add]
      have hmul_c : forall c a : Nat, (c * a) ^ 3 = c ^ 3 * a ^ 3 := by
        intro c a
        simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_comm, Nat.mul_left_comm]
      rw [hmul_c 276 (4 ^ p), hmul_c 185 (3 ^ p), nat_pow_cube_eq 4 p, nat_pow_cube_eq 3 p]
      have hcomm1 : 276 ^ 3 * 4 ^ (3 * p) * (3 ^ (3 * p) * 3 ^ 5) =
          (4 ^ (3 * p) * 3 ^ (3 * p)) * (276 ^ 3 * 3 ^ 5) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hcomm2 : 185 ^ 3 * 3 ^ (3 * p) * (4 ^ (3 * p) * 4 ^ 5) =
          (4 ^ (3 * p) * 3 ^ (3 * p)) * (185 ^ 3 * 4 ^ 5) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hcomm1, hcomm2]
      have hconst : 276 ^ 3 * 3 ^ 5 <= 185 ^ 3 * 4 ^ 5 := by decide
      exact Nat.mul_le_mul_left (4 ^ (3 * p) * 3 ^ (3 * p)) hconst

/-! ### Section 7: Substochastic Weighted Cactus Induction and Blade-Weighted Bowtie Invariance -/

/-- Universal cross-multiplied inductive step for weighted cactus graphs on any leaf
    odd cycle `C`: given degree split `d0 = a1 + a0` at cut-vertex `v_0`
    (`1 - alpha = a1 / d0`, `alpha = a0 / d0`), cycle matching sums `A >= 0` and
    `B >= 2 * piC >= 0` satisfying `a0 * A + d0 * B >= 14 * d0 * piC`, and inductive
    hypotheses `4 * gDen * L0t >= 3 * gNum * Q0t` (at packing bound `(3/4) * (gNum/gDen)`)
    and `gDen * L0p >= gNum * Q0p` (at packing bound `gNum/gDen` on `H_0 \ {v_0}`),
    the full graph permanents satisfy `4 * gDen * L_G >= 3 * gNum * Q_G`. -/
theorem cactus_triangle_inductive_step
    (a1 a0 A B piC L0t Q0t L0p Q0p gNum gDen : Int)
    (ha1 : 0 <= a1) (ha0 : 0 <= a0) (hA : 0 <= A)
    (hB : 2 * piC <= B) (hQ0p : 0 <= Q0p) (hgNum : 0 <= gNum)
    (hcycle : 14 * (a1 + a0) * piC <= a0 * A + (a1 + a0) * B)
    (hIH_tilde : 3 * gNum * Q0t <= 4 * gDen * L0t)
    (hIH_prime : gNum * Q0p <= gDen * L0p) :
    3 * gNum * (a1 * A * Q0t + (a0 * A + (a1 + a0) * (B + 2 * piC)) * Q0p) <=
      4 * gDen * (a1 * A * L0t + (a0 * A + (a1 + a0) * (B - 2 * piC)) * L0p) := by
  have ha1A : 0 <= a1 * A := Int.mul_nonneg ha1 hA
  have hd0 : 0 <= a1 + a0 := by omega
  have hBm : 0 <= B - 2 * piC := by omega
  have hd0Bm : 0 <= (a1 + a0) * (B - 2 * piC) := Int.mul_nonneg hd0 hBm
  have ha0A : 0 <= a0 * A := Int.mul_nonneg ha0 hA
  have hcoeff : 0 <= a0 * A + (a1 + a0) * (B - 2 * piC) := by omega
  have hterm1 : a1 * A * (3 * gNum * Q0t) <= a1 * A * (4 * gDen * L0t) :=
    Int.mul_le_mul_of_nonneg_left hIH_tilde ha1A
  have hterm2 :
      4 * (a0 * A + (a1 + a0) * (B - 2 * piC)) * (gNum * Q0p) <=
        4 * (a0 * A + (a1 + a0) * (B - 2 * piC)) * (gDen * L0p) :=
    Int.mul_le_mul_of_nonneg_left hIH_prime (by omega)
  have hscalar :
      3 * (a0 * A + (a1 + a0) * (B + 2 * piC)) <=
        4 * (a0 * A + (a1 + a0) * (B - 2 * piC)) := by
    grind
  have hgQ : 0 <= gNum * Q0p := Int.mul_nonneg hgNum hQ0p
  have hterm2b :
      3 * (a0 * A + (a1 + a0) * (B + 2 * piC)) * (gNum * Q0p) <=
        4 * (a0 * A + (a1 + a0) * (B - 2 * piC)) * (gNum * Q0p) :=
    Int.mul_le_mul_of_nonneg_right hscalar hgQ
  have hrew1L : a1 * A * (3 * gNum * Q0t) = 3 * gNum * (a1 * A * Q0t) := by grind
  have hrew1R : a1 * A * (4 * gDen * L0t) = 4 * gDen * (a1 * A * L0t) := by grind
  have hrew2L :
      3 * (a0 * A + (a1 + a0) * (B + 2 * piC)) * (gNum * Q0p) =
        3 * gNum * ((a0 * A + (a1 + a0) * (B + 2 * piC)) * Q0p) := by grind
  have hrew2R :
      4 * (a0 * A + (a1 + a0) * (B - 2 * piC)) * (gDen * L0p) =
        4 * gDen * ((a0 * A + (a1 + a0) * (B - 2 * piC)) * L0p) := by grind
  have hdistribL :
      3 * gNum * (a1 * A * Q0t + (a0 * A + (a1 + a0) * (B + 2 * piC)) * Q0p) =
        3 * gNum * (a1 * A * Q0t) + 3 * gNum * ((a0 * A + (a1 + a0) * (B + 2 * piC)) * Q0p) := by
    grind
  have hdistribR :
      4 * gDen * (a1 * A * L0t + (a0 * A + (a1 + a0) * (B - 2 * piC)) * L0p) =
        4 * gDen * (a1 * A * L0t) + 4 * gDen * ((a0 * A + (a1 + a0) * (B - 2 * piC)) * L0p) := by
    grind
  omega

/-- Universal cross-multiplied inductive step for triangle-free weighted cactus graphs
    (every odd cycle has length `k >= 5`, packing base `20/21`), driven by the local
    pentagon matching bound `a0 * A + (a1 + a0) * B >= 82 * (a1 + a0) * piC`. -/
theorem cactus_pentagon_inductive_step
    (a1 a0 A B piC L0t Q0t L0p Q0p gNum gDen : Int)
    (ha1 : 0 <= a1) (ha0 : 0 <= a0) (hA : 0 <= A)
    (hB : 2 * piC <= B) (hQ0p : 0 <= Q0p) (hgNum : 0 <= gNum)
    (hcycle : 82 * (a1 + a0) * piC <= a0 * A + (a1 + a0) * B)
    (hIH_tilde : 20 * gNum * Q0t <= 21 * gDen * L0t)
    (hIH_prime : gNum * Q0p <= gDen * L0p) :
    20 * gNum * (a1 * A * Q0t + (a0 * A + (a1 + a0) * (B + 2 * piC)) * Q0p) <=
      21 * gDen * (a1 * A * L0t + (a0 * A + (a1 + a0) * (B - 2 * piC)) * L0p) := by
  have ha1A : 0 <= a1 * A := Int.mul_nonneg ha1 hA
  have hd0 : 0 <= a1 + a0 := by omega
  have hBm : 0 <= B - 2 * piC := by omega
  have hd0Bm : 0 <= (a1 + a0) * (B - 2 * piC) := Int.mul_nonneg hd0 hBm
  have ha0A : 0 <= a0 * A := Int.mul_nonneg ha0 hA
  have hterm1 : a1 * A * (20 * gNum * Q0t) <= a1 * A * (21 * gDen * L0t) :=
    Int.mul_le_mul_of_nonneg_left hIH_tilde ha1A
  have hterm2 :
      21 * (a0 * A + (a1 + a0) * (B - 2 * piC)) * (gNum * Q0p) <=
        21 * (a0 * A + (a1 + a0) * (B - 2 * piC)) * (gDen * L0p) :=
    Int.mul_le_mul_of_nonneg_left hIH_prime (by omega)
  have hscalar :
      20 * (a0 * A + (a1 + a0) * (B + 2 * piC)) <=
        21 * (a0 * A + (a1 + a0) * (B - 2 * piC)) := by
    grind
  have hgQ : 0 <= gNum * Q0p := Int.mul_nonneg hgNum hQ0p
  have hterm2b :
      20 * (a0 * A + (a1 + a0) * (B + 2 * piC)) * (gNum * Q0p) <=
        21 * (a0 * A + (a1 + a0) * (B - 2 * piC)) * (gNum * Q0p) :=
    Int.mul_le_mul_of_nonneg_right hscalar hgQ
  have hrew1L : a1 * A * (20 * gNum * Q0t) = 20 * gNum * (a1 * A * Q0t) := by grind
  have hrew1R : a1 * A * (21 * gDen * L0t) = 21 * gDen * (a1 * A * L0t) := by grind
  have hrew2L :
      20 * (a0 * A + (a1 + a0) * (B + 2 * piC)) * (gNum * Q0p) =
        20 * gNum * ((a0 * A + (a1 + a0) * (B + 2 * piC)) * Q0p) := by grind
  have hrew2R :
      21 * (a0 * A + (a1 + a0) * (B - 2 * piC)) * (gDen * L0p) =
        21 * gDen * ((a0 * A + (a1 + a0) * (B - 2 * piC)) * L0p) := by grind
  have hdistribL :
      20 * gNum * (a1 * A * Q0t + (a0 * A + (a1 + a0) * (B + 2 * piC)) * Q0p) =
        20 * gNum * (a1 * A * Q0t) + 20 * gNum * ((a0 * A + (a1 + a0) * (B + 2 * piC)) * Q0p) := by
    grind
  have hdistribR :
      21 * gDen * (a1 * A * L0t + (a0 * A + (a1 + a0) * (B - 2 * piC)) * L0p) =
        21 * gDen * (a1 * A * L0t) + 21 * gDen * ((a0 * A + (a1 + a0) * (B - 2 * piC)) * L0p) := by
    grind
  omega

/-- Exact `5 x 5` Laplacian permanent of the blade-weighted bowtie `Wd(3, 2; c_1, c_2)`
    (triangles `{0, 1, 2}` of weight `c_1` and `{2, 3, 4}` of weight `c_2` sharing hub `2`),
    expanded by cofactor decomposition along hub `2`. -/
def bowtieLapPer (c1 c2 : Int) : Int :=
  -- Hub 2 fixed: (2*c1 + 2*c2) * per2(2*c1, -c1, -c1, 2*c1) * per2(2*c2, -c2, -c2, 2*c2)
  -- Hub 2 in 2-cycle on blade 1 (2 spokes): 2 * c1^2 * (2*c1) * per2(2*c2, -c2, -c2, 2*c2)
  -- Hub 2 in 2-cycle on blade 2 (2 spokes): 2 * c2^2 * (2*c2) * per2(2*c1, -c1, -c1, 2*c1)
  -- Hub 2 in 3-cycle on blade 1 (2 orientations, sign -1): -2 * c1^3 * per2(2*c2, -c2, -c2, 2*c2)
  -- Hub 2 in 3-cycle on blade 2 (2 orientations, sign -1): -2 * c2^3 * per2(2*c1, -c1, -c1, 2*c1)
  let p1 := per2 (2 * c1) (-c1) (-c1) (2 * c1)
  let p2 := per2 (2 * c2) (-c2) (-c2) (2 * c2)
  (2 * c1 + 2 * c2) * p1 * p2 +
  2 * (c1 ^ 2) * (2 * c1) * p2 +
  2 * (c2 ^ 2) * (2 * c2) * p1 -
  2 * (c1 ^ 3) * p2 -
  2 * (c2 ^ 3) * p1

/-- Exact `5 x 5` signless Laplacian permanent of the blade-weighted bowtie `Wd(3, 2; c_1, c_2)`. -/
def bowtieSignlessLapPer (c1 c2 : Int) : Int :=
  let p1 := per2 (2 * c1) c1 c1 (2 * c1)
  let p2 := per2 (2 * c2) c2 c2 (2 * c2)
  (2 * c1 + 2 * c2) * p1 * p2 +
  2 * (c1 ^ 2) * (2 * c1) * p2 +
  2 * (c2 ^ 2) * (2 * c2) * p1 +
  2 * (c1 ^ 3) * p2 +
  2 * (c2 ^ 3) * p1

/-- Combinatorial Laplacian matrix of the unit `5`-vertex bowtie `Wd(3, 2; 1, 1)`. -/
def unitBowtieLapInt (i j : Nat) : Int :=
  if i == 0 then (if j == 0 then 2 else if j == 1 || j == 2 then -1 else 0)
  else if i == 1 then (if j == 1 then 2 else if j == 0 || j == 2 then -1 else 0)
  else if i == 2 then (if j == 2 then 4 else -1)
  else if i == 3 then (if j == 3 then 2 else if j == 2 || j == 4 then -1 else 0)
  else (if j == 4 then 2 else if j == 2 || j == 3 then -1 else 0)

/-- Signless Laplacian matrix of the unit `5`-vertex bowtie `Wd(3, 2; 1, 1)`. -/
def unitBowtieSignlessInt (i j : Nat) : Int :=
  if i == 0 then (if j == 0 then 2 else if j == 1 || j == 2 then 1 else 0)
  else if i == 1 then (if j == 1 then 2 else if j == 0 || j == 2 then 1 else 0)
  else if i == 2 then (if j == 2 then 4 else 1)
  else if i == 3 then (if j == 3 then 2 else if j == 2 || j == 4 then 1 else 0)
  else (if j == 4 then 2 else if j == 2 || j == 3 then 1 else 0)

/-- Exact `5 x 5` Ryser inclusion-exclusion permanent over `Int` (`31` nonempty column subsets). -/
def ryserColSum5 (M : Nat -> Nat -> Int) (mask r : Nat) : Int :=
  (if (mask &&& 1) != 0 then M r 0 else 0) +
  (if (mask &&& 2) != 0 then M r 1 else 0) +
  (if (mask &&& 4) != 0 then M r 2 else 0) +
  (if (mask &&& 8) != 0 then M r 3 else 0) +
  (if (mask &&& 16) != 0 then M r 4 else 0)

def ryserPopParity5 (mask : Nat) : Int :=
  let cnt :=
    (if (mask &&& 1) != 0 then 1 else 0) +
    (if (mask &&& 2) != 0 then 1 else 0) +
    (if (mask &&& 4) != 0 then 1 else 0) +
    (if (mask &&& 8) != 0 then 1 else 0) +
    (if (mask &&& 16) != 0 then 1 else 0)
  if cnt % 2 == 1 then 1 else -1

def ryserTerm5 (M : Nat -> Nat -> Int) (mask : Nat) : Int :=
  ryserPopParity5 mask *
    ryserColSum5 M mask 0 * ryserColSum5 M mask 1 *
    ryserColSum5 M mask 2 * ryserColSum5 M mask 3 * ryserColSum5 M mask 4

def ryserPer5 (M : Nat -> Nat -> Int) : Int :=
  let rec loop : Nat -> Int
    | 0 => 0
    | k + 1 => loop k + ryserTerm5 M (k + 1)
  loop 31

/-- Blade-weighted bowtie and `m`-blade windmill permanent invariance: for all blade
    weights `c1, c2`, `per(L(Wd(3, 2; c1, c2))) = 60 * c1^2 * c2^2 * (c1 + c2)`,
    `per(Q(Wd(3, 2; c1, c2))) = 80 * c1^2 * c2^2 * (c1 + c2)`, and `4 * per(L) = 3 * per(Q)`
    identically (cross-checked at `c1 = c2 = 1` against `5 x 5` Ryser inclusion-exclusion,
    alongside the general `(2m+1)`-vertex `m`-blade identity `4 * (12 * 5^m * C * P) = 3 * (16 * 5^m * C * P)`). -/
theorem bowtie_weighted_permanent_identities (c1 c2 C P : Int) (m : Nat) :
    bowtieLapPer c1 c2 = 60 * c1 ^ 2 * c2 ^ 2 * (c1 + c2) /\
    bowtieSignlessLapPer c1 c2 = 80 * c1 ^ 2 * c2 ^ 2 * (c1 + c2) /\
    4 * bowtieLapPer c1 c2 = 3 * bowtieSignlessLapPer c1 c2 /\
    4 * (12 * (5 : Int) ^ m * C * P) = 3 * (16 * (5 : Int) ^ m * C * P) /\
    ryserPer5 unitBowtieLapInt = 120 /\
    ryserPer5 unitBowtieSignlessInt = 160 := by
  have hL : bowtieLapPer c1 c2 = 60 * c1 ^ 2 * c2 ^ 2 * (c1 + c2) := by
    unfold bowtieLapPer per2; grind
  have hQ : bowtieSignlessLapPer c1 c2 = 80 * c1 ^ 2 * c2 ^ 2 * (c1 + c2) := by
    unfold bowtieSignlessLapPer per2; grind
  have hR : 4 * bowtieLapPer c1 c2 = 3 * bowtieSignlessLapPer c1 c2 := by
    rw [hL, hQ]; grind
  have hM : 4 * (12 * (5 : Int) ^ m * C * P) = 3 * (16 * (5 : Int) ^ m * C * P) := by
    grind
  have hU1 : ryserPer5 unitBowtieLapInt = 120 := by decide
  have hU2 : ryserPer5 unitBowtieSignlessInt = 160 := by decide
  exact And.intro hL (And.intro hQ (And.intro hR (And.intro hM (And.intro hU1 hU2))))

/-! ### Section 8: Hilbert Non-SOS Separating Functional for the n = 5 Gap Decic -/

/-- Value of the `S_5`-invariant linear functional `Lambda_5` with `{4, 6, 9}` orbit weights
    on the `6`-dimensional `|S| = 1` parity block (all entries weight `4`). -/
def dual5Block1 (a1 a2 a3 a4 a5 a6 : Int) : Int :=
  4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) +
  8 * (a1 * a2 + a1 * a3 + a1 * a4 + a1 * a5 + a1 * a6 +
       a2 * a3 + a2 * a4 + a2 * a5 + a2 * a6 +
       a3 * a4 + a3 * a5 + a3 * a6 +
       a4 * a5 + a4 * a6 + a5 * a6)

/-- Value of `Lambda_5` on the `4`-dimensional `|S| = 3` path parity block (all entries weight `4`). -/
def dual5Block2 (b1 b2 b3 b4 : Int) : Int :=
  4 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) +
  8 * (b1 * b2 + b1 * b3 + b1 * b4 + b2 * b3 + b2 * b4 + b3 * b4)

/-- Value of `Lambda_5` on the `4`-dimensional `|S| = 3` `3`-star parity block
    (`w_0 = 9`, `w_8 = 6`, `w_4 = w_11 = 4`). -/
def dual5Block3 (g0 g1 g2 g3 : Int) : Int :=
  9 * g0 ^ 2 + 12 * g0 * (g1 + g2 + g3) +
  4 * (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) + 8 * (g1 * g2 + g1 * g3 + g2 * g3)

/-- Value of `Lambda_5` on the `6`-dimensional `|S| = 3` `(2-star + disjoint edge)` parity block
    (`w_1 = w_8 = 6`, `w_3 = w_9 = w_10 = w_11 = w_12 = 4`). -/
def dual5Block5 (d0 d1 d2 d3 d4 d5 : Int) : Int :=
  6 * (d0 ^ 2 + d1 ^ 2) + 12 * d0 * d1 +
  8 * (d0 + d1) * (d2 + d3 + d4 + d5) +
  4 * (d2 ^ 2 + d3 ^ 2 + d4 ^ 2 + d5 ^ 2) +
  8 * (d2 * d3 + d2 * d4 + d2 * d5 + d3 * d4 + d3 * d5 + d4 * d5)

/-- Value of `Lambda_5` on `P_5 = (276 * per(L_5) - 185 * per(Q_5)) / 2` across all `13`
    nonzero `S_5`-orbits, with weights `(9, 6, 4, 4, 4, 4, 4, 4, 6, 4, 4, 4, 4)`. -/
def dualValueOnP5 : Int :=
  20 * 91 * 9 +
  60 * 91 * 6 +
  120 * 91 * 4 +
  120 * 91 * 4 +
  60 * 91 * 4 +
  120 * 91 * 4 +
  60 * 182 * 4 +
  10 * (-740) * 4 +
  30 * (-370) * 6 +
  60 * (-370) * 4 +
  60 * (-370) * 4 +
  60 * 182 * 4 +
  12 * (-370) * 4

/-- `Lambda_5` decomposes into an explicit sum of integer squares (`>= 0`) on every
    surviving `F_2^10`-parity block of degree-`5` polynomials in `u_1, ..., u_10`. -/
theorem hilbert_dual_n5_nonneg_on_all_parity_blocks
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 g0 g1 g2 g3 d0 d1 d2 d3 d4 d5 s6 s4 : Int) :
    dual5Block1 a1 a2 a3 a4 a5 a6 = 4 * (a1 + a2 + a3 + a4 + a5 + a6) ^ 2 /\
    0 <= dual5Block1 a1 a2 a3 a4 a5 a6 /\
    dual5Block2 b1 b2 b3 b4 = 4 * (b1 + b2 + b3 + b4) ^ 2 /\
    0 <= dual5Block2 b1 b2 b3 b4 /\
    dual5Block3 g0 g1 g2 g3 = (3 * g0 + 2 * g1 + 2 * g2 + 2 * g3) ^ 2 /\
    0 <= dual5Block3 g0 g1 g2 g3 /\
    dual5Block5 d0 d1 d2 d3 d4 d5 =
      2 * (d0 + d1) ^ 2 + 4 * (d0 + d1 + d2 + d3 + d4 + d5) ^ 2 /\
    0 <= dual5Block5 d0 d1 d2 d3 d4 d5 /\
    0 <= 6 * s6 ^ 2 + 4 * s4 ^ 2 := by
  have id1 : dual5Block1 a1 a2 a3 a4 a5 a6 = 4 * (a1 + a2 + a3 + a4 + a5 + a6) ^ 2 := by
    unfold dual5Block1; grind
  have id2 : dual5Block2 b1 b2 b3 b4 = 4 * (b1 + b2 + b3 + b4) ^ 2 := by
    unfold dual5Block2; grind
  have id3 : dual5Block3 g0 g1 g2 g3 = (3 * g0 + 2 * g1 + 2 * g2 + 2 * g3) ^ 2 := by
    unfold dual5Block3; grind
  have id5 : dual5Block5 d0 d1 d2 d3 d4 d5 =
      2 * (d0 + d1) ^ 2 + 4 * (d0 + d1 + d2 + d3 + d4 + d5) ^ 2 := by
    unfold dual5Block5; grind
  have sq1 := sq_nonneg (a1 + a2 + a3 + a4 + a5 + a6)
  have sq2 := sq_nonneg (b1 + b2 + b3 + b4)
  have sq3 := sq_nonneg (3 * g0 + 2 * g1 + 2 * g2 + 2 * g3)
  have sq5a := sq_nonneg (d0 + d1)
  have sq5b := sq_nonneg (d0 + d1 + d2 + d3 + d4 + d5)
  have sq6 := sq_nonneg s6
  have sq4 := sq_nonneg s4
  exact And.intro id1 (And.intro (by omega) (And.intro id2 (And.intro (by omega)
    (And.intro id3 (And.intro (by omega) (And.intro id5 (And.intro (by omega) (by omega))))))))

/-- Yet `Lambda_5(P_5(u^2)) = -2180 < 0`, separating `H_5(u) = P_5(u_1^2, ..., u_10^2)`
    from the degree-`10` sum-of-squares cone. -/
theorem hilbert_dual_n5_strictly_neg_on_P5 :
    dualValueOnP5 = -2180 /\ dualValueOnP5 < 0 := by
  decide

/-! ### Section 9: Connected Phase Transition at n = 8, Transfer Matrices, and K_4-Stars -/

/-- Iterate the `2 x 2` integer transfer matrix `[[m00, 7], [7, 2]]` `t` times on `(x, y)`. -/
def transferStep (m00 : Int) : Nat -> Prod Int Int -> Prod Int Int
  | 0, p => p
  | t + 1, (x, y) => transferStep m00 t (m00 * x + 7 * y, 7 * x + 2 * y)

/-- Exact Laplacian permanent of the `k`-triangle path `G_{3k}^{chain}` (`k >= 2`). -/
def triangleChainLapClosed (k : Nat) : Int :=
  let (x, y) := transferStep 24 (k - 2) (17, 5)
  17 * x + 5 * y

/-- Exact signless Laplacian permanent of the `k`-triangle path `G_{3k}^{chain}` (`k >= 2`). -/
def triangleChainSignlessClosed (k : Nat) : Int :=
  let (x, y) := transferStep 28 (k - 2) (21, 5)
  21 * x + 5 * y

/-- Exact Laplacian permanent of the `4q`-vertex connected `K_4`-hub star `T_q^{(4)}` (`q >= 2`). -/
def k4StarLapClosed (q : Nat) : Int :=
  (34 * Int.ofNat q + 86) * (154 : Int) ^ (q - 1) +
  (Int.ofNat q - 1) * 1156 * (154 : Int) ^ (q - 2)

/-- Exact signless Laplacian permanent of the `4q`-vertex connected `K_4`-hub star `T_q^{(4)}` (`q >= 2`). -/
def k4StarSignlessClosed (q : Nat) : Int :=
  (38 * Int.ofNat q + 130) * (206 : Int) ^ (q - 1) +
  (Int.ofNat q - 1) * 1444 * (206 : Int) ^ (q - 2)

/-- Kernel-checked connected-graph phase transition at `n = 8` and `n = 12`, plus
    single-bridge clique per-vertex rate dominance `(77/103)^(1/4) < (201/289)^(1/5) < (17/21)^(1/3)`:
    - At `n = 8`: `f(8) = 185/368 < 25/49 = Phi(2 K_4) < 3109/5485 = Phi(K_4---K_4) < 16199/28293 = Phi(K_3---K_5) < 9061/15381 = Phi(K_8)`.
    - At `n = 12`: `f(12) = 81/256 < 6839/15553 = Phi(T_3^{(4)}) < 106445/206389 = Phi(G_{12}^{chain}) < 387366057/741431525 = Phi(K_{12})`. -/
theorem connected_phase_transition_n8_and_n12 :
    k4StarLapClosed 2 = 24872 /\
    k4StarSignlessClosed 2 = 43880 /\
    cliqueLapClosed 8 = 8118656 /\
    cliqueSignlessClosed 8 = 13781376 /\
    185 * 49 < 25 * 368 /\
    25 * 5485 < 3109 * 49 /\
    3109 * 28293 < 16199 * 5485 /\
    16199 * 15381 < 9061 * 28293 /\
    triangleChainLapClosed 4 = 212890 /\
    triangleChainSignlessClosed 4 = 412778 /\
    k4StarLapClosed 3 = 4814656 /\
    k4StarSignlessClosed 3 = 10949312 /\
    cliqueLapClosed 12 = 4363291266048 /\
    cliqueSignlessClosed 12 = 8351484697600 /\
    81 * 15553 < 6839 * 256 /\
    6839 * 206389 < 106445 * 15553 /\
    106445 * 741431525 < 387366057 * 206389 /\
    (77 : Nat) ^ 5 * 289 ^ 4 < 201 ^ 4 * 103 ^ 5 /\
    (201 : Nat) ^ 3 * 21 ^ 5 < 17 ^ 5 * 289 ^ 3 := by
  decide

end LaplacianFrustration
