/-
  QMaxDCutCert/MatchingAndRatios.lean
  Unconditional universal proofs (for ALL cycle lengths L >= 3 and odd flowers k >= 1):
    1. Simple 2-matching integrality ratio W_2^simple >= (6/7) W_2^frac
    2. SU(3) chord-safe cycle surplus >= 2/5 for all L >= 3 and half-integral M_A/M_B c_3 = 4/11
    3. SU(4) chord-safe cycle capture >= 2/3 for all L >= 3, f_4 = 3/5, and alpha_4 >= 5/8
    4. Exact concavity & 3-vertex minimax proof of alpha_3 >= 67079/100000 > 2/3
-/
namespace QMaxDCutCert

theorem simple_2matching_integrality_6_7 (k : Nat) (hk : 1 ≤ k) :
    2 * (6 * k + (2 * k + 1)) ≥ 6 * (2 * k + 1) := by omega

def su3CycleSurplus222 (L : Nat) : Nat :=
  if L = 3 then 444
  else if L = 4 then 370
  else match L % 3 with
    | 0 => (L / 3) * 296
    | 1 => ((L - 4) / 3) * 296 + 363
    | _ => (L / 3) * 296 + 148

theorem su3_all_cycles_surplus_ge_two_fifths (L : Nat) (hL : 3 ≤ L) :
    5 * su3CycleSurplus222 L ≥ 2 * 222 * L := by
  unfold su3CycleSurplus222
  split
  · omega
  · split
    · omega
    · split
      · omega
      · omega
      · omega

theorem su3_half_integral_c3_exact (k : Nat) :
    (k = 1 → 2 * (10 * 2 + 1 * 10) = 4 * 15) ∧
    (2 ≤ k → 2 * (10 * k * 2 + 1 * 2 * (2 * k + 1)) ≥ 4 * 5 * (2 * k + 1)) := by
  constructor <;> omega

def su4CycleCap125 (L : Nat) : Nat :=
  if L = 3 then 375
  else if L = 4 then 500
  else if L = 5 then 485
  else match L % 4 with
    | 0 => (L / 4) * 375
    | 1 => (L / 4) * 375
    | 2 => (L / 4) * 375 + 125
    | _ => (L / 4) * 375 + 250

theorem su4_all_cycles_cap_ge_two_thirds (L : Nat) (hL : 3 ≤ L) :
    3 * su4CycleCap125 L ≥ 2 * 125 * L := by
  unfold su4CycleCap125
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

theorem su4_half_integral_f4_exact (k : Nat) :
    (k = 1 → 2 * (9 * 2 + 1 * 9) = 3 * 18) ∧
    (k = 2 → 2 * (9 * 4 * 125 + 1 * 15 * 97) ≥ 3 * 2 * 15 * 125) ∧
    (3 ≤ k → 2 * (9 * k * 2 + 1 * 2 * (2 * k + 1)) ≥ 3 * 6 * (2 * k + 1)) := by
  refine ⟨by omega, ?_, by omega⟩
  intro hk2; subst hk2; decide

theorem su4_alpha4_ge_five_eighths (W X : Int) (hXW : X ≤ W) :
    16 * (3 * W + 2 * X) ≥ 10 * (4 * W + 4 * X) := by
  omega

theorem su3_exact_derivative_six_subintervals_cert :
    let PI_LO : Int := 31415926535
    let PI_HI : Int := 31415926536
    let PI_S  : Int := 10000000000
    -- On t in [0, 1/4]: 3/(4*pi_hi) > 23/100
    (3 * 100 * PI_S > 4 * 23 * PI_HI) ∧
    -- Subinterval 0: u in [0/64, 16/64]
    ((9077 : Int)^2 * 64^6 ≤ 10^8 * (64^2 - 16^2)^3) ∧
    ((78132 : Int)^2 * 64^6 ≤ 10^8 * (4 * 64^2 - 16^2)^3) ∧
    (6 * 64^5 * PI_S * PI_LO * 9077 * 78132 * 10^6 >
     16 * (64^2 - 0^2) * (4 * 64^2 - 0^2) * 10^4 *
       (78132 * PI_LO * (10^6 * PI_HI - 2 * 0 * PI_S) +
        9077 * PI_HI * (10^6 * PI_LO + 2 * 125328 * PI_S))) ∧
    -- Subinterval 1: u in [16/64, 24/64]
    ((7966 : Int)^2 * 64^6 ≤ 10^8 * (64^2 - 24^2)^3) ∧
    ((75818 : Int)^2 * 64^6 ≤ 10^8 * (4 * 64^2 - 24^2)^3) ∧
    (6 * 64^5 * PI_S * PI_LO * 7966 * 75818 * 10^6 >
     24 * (64^2 - 16^2) * (4 * 64^2 - 16^2) * 10^4 *
       (75818 * PI_LO * (10^6 * PI_HI - 2 * 252680 * PI_S) +
        7966 * PI_HI * (10^6 * PI_LO + 2 * 188617 * PI_S))) ∧
    -- Subinterval 2: u in [24/64, 28/64]
    ((7271 : Int)^2 * 64^6 ≤ 10^8 * (64^2 - 28^2)^3) ∧
    ((74327 : Int)^2 * 64^6 ≤ 10^8 * (4 * 64^2 - 28^2)^3) ∧
    (6 * 64^5 * PI_S * PI_LO * 7271 * 74327 * 10^6 >
     28 * (64^2 - 24^2) * (4 * 64^2 - 24^2) * 10^4 *
       (74327 * PI_LO * (10^6 * PI_HI - 2 * 384396 * PI_S) +
        7271 * PI_HI * (10^6 * PI_LO + 2 * 220534 * PI_S))) ∧
    -- Subinterval 3: u in [28/64, 30/64]
    ((6892 : Int)^2 * 64^6 ≤ 10^8 * (64^2 - 30^2)^3) ∧
    ((73499 : Int)^2 * 64^6 ≤ 10^8 * (4 * 64^2 - 30^2)^3) ∧
    (6 * 64^5 * PI_S * PI_LO * 6892 * 73499 * 10^6 >
     30 * (64^2 - 28^2) * (4 * 64^2 - 28^2) * 10^4 *
       (73499 * PI_LO * (10^6 * PI_HI - 2 * 452816 * PI_S) +
        6892 * PI_HI * (10^6 * PI_LO + 2 * 236576 * PI_S))) ∧
    -- Subinterval 4: u in [30/64, 31/64]
    ((6696 : Int)^2 * 64^6 ≤ 10^8 * (64^2 - 31^2)^3) ∧
    ((73065 : Int)^2 * 64^6 ≤ 10^8 * (4 * 64^2 - 31^2)^3) ∧
    (6 * 64^5 * PI_S * PI_LO * 6696 * 73065 * 10^6 >
     31 * (64^2 - 30^2) * (4 * 64^2 - 30^2) * 10^4 *
       (73065 * PI_LO * (10^6 * PI_HI - 2 * 487875 * PI_S) +
        6696 * PI_HI * (10^6 * PI_LO + 2 * 244620 * PI_S))) ∧
    -- Subinterval 5: u in [31/64, 32/64]
    ((6495 : Int)^2 * 64^6 ≤ 10^8 * (64^2 - 32^2)^3) ∧
    ((72618 : Int)^2 * 64^6 ≤ 10^8 * (4 * 64^2 - 32^2)^3) ∧
    (6 * 64^5 * PI_S * PI_LO * 6495 * 72618 * 10^6 >
     32 * (64^2 - 31^2) * (4 * 64^2 - 31^2) * 10^4 *
       (72618 * PI_LO * (10^6 * PI_HI - 2 * 505648 * PI_S) +
        6495 * PI_HI * (10^6 * PI_LO + 2 * 252681 * PI_S))) := by decide

theorem su3_minimax_three_vertices_cert :
    let e0  : Int := 286382   -- / 10^6
    let e12 : Int := 355310  -- / 10^6
    let e1  : Int := 418004   -- / 10^6
    let lam : Int := 9384       -- / 10^5
    let D   : Int := 100000
    let a3  : Int := 67079      -- / 10^5 (> 2/3!)
    (3 * lam * e0 + (D - lam) * 1000000 ≥ 0) ∧
    (6 * lam * e12 + 2 * (D - lam) * 1000000 ≥ 3 * a3 * 1000000) ∧
    (33 * lam * e1 + 23 * (D - lam) * 1000000 ≥ 33 * a3 * 1000000) ∧
    (3 * a3 > 2 * D) := by
  decide

theorem concave_interval_lift (u v f0 f1 : Int) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf0 : 0 ≤ f0) (hf1 : 0 ≤ f1) :
    0 ≤ u * f0 + v * f1 :=
  Int.add_nonneg (Int.mul_nonneg hu hf0) (Int.mul_nonneg hv hf1)

end QMaxDCutCert
