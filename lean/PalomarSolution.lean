/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`PalomarSolution.lean`) — Behrend4cRecord.
Discharges all 7 headline targets from `PalomarChallenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice` (`[propext, Quot.sound]` only).
-/
module

public import Behrend4cRecord.CarryExclusion

@[expose] public section

namespace Behrend4cRecord.Palomar

structure RatP where
  num : Int
  den : Nat

def rmk (n : Int) (d : Nat) : RatP := ⟨n, d⟩
def rof (n : Nat) : RatP := ⟨(n : Int), 1⟩
def rred (x : RatP) : RatP :=
  let g := Nat.gcd x.num.natAbs x.den
  if g == 0 then x else ⟨x.num / (g : Int), x.den / g⟩
def radd (x y : RatP) : RatP := ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩
def rsub (x y : RatP) : RatP := ⟨x.num * y.den - y.num * x.den, x.den * y.den⟩
def rmul (x y : RatP) : RatP := ⟨x.num * y.num, x.den * y.den⟩
def rpow (x : RatP) : Nat → RatP
  | 0 => rof 1
  | n + 1 => rmul (rpow x n) x
def rlt (x y : RatP) : Prop := x.num * y.den < y.num * x.den
def rle (x y : RatP) : Prop := x.num * y.den ≤ y.num * x.den
def req (x y : RatP) : Prop := x.num * y.den = y.num * x.den

def qA : RatP := rmk 49152 72464
def qB : RatP := rmk 49152 41404
def qG : RatP := rred (rsub qB (rmul (rof 2) qA))
def qT : RatP := rred (rmul (rmul (rof 440) qB) (rmk 1 49152))
def qR : RatP := rmk 18116 49152
def qKappa : RatP := rmk 67 10000
def qLam : RatP := rmk 145129586 250000000
def qAux : RatP := rmk 580518355 1000000000
def qGuLam : RatP := rmk 14512951 25000000
def qCChi : RatP := rmk 9 40
def qChiNeg : RatP := rmk 4153 100000
def qChiPos : RatP := rmk 12457 100000
def qEpsM : RatP := rmk 1 500
def qMixedCoeff : RatP := rmk 317 1000000
def qTargetC4c : RatP := rmk 2505332615 1000000000
def qGuC4c : RatP := rmk 2505333822 1000000000
def qTargetCnat : RatP := rmk 2085826309 1000000000

def atanhGo (z2 : RatP) : Nat → Nat → RatP → RatP → RatP
  | 0, _, _, acc => acc
  | k + 1, j, cur, acc =>
      let term := rred (rmul (rmul (rof 2) cur) (rmk 1 (2 * j + 1)))
      atanhGo z2 k (j + 1) (rred (rmul cur z2)) (rred (radd acc term))

def atanhPartial (z : RatP) (m : Nat) : RatP :=
  atanhGo (rred (rmul z z)) m 0 z (rof 0)

def zInvLam : RatP := rred (rmul (rsub (rof 1) qLam) (rmk 250000000 395129586))
def zTwo : RatP := rmk 1 3

def lnInvLamTail : RatP :=
  let z := zInvLam
  let oneMinusZ2 := rred (rsub (rof 1) (rred (rmul z z)))
  let z21 := rred (rpow z 21)
  rred (rmul (rmul (rmul (rof 2) z21) (rmk 1 21)) (rmk (oneMinusZ2.den : Int) oneMinusZ2.num.natAbs))

def lnInvLamUB : RatP := rred (radd (atanhPartial zInvLam 10) lnInvLamTail)
def ln2LB : RatP := atanhPartial zTwo 10

theorem t1_lemma1_surplus :
    ∀ a B t σ x : Int,
      let g := B - 2 * a
      let bt := B * (1 - 3 * t)
      let z := x + σ * t
      let q2 := -(g * σ * t)
      let u2 := (bt - g) * x
      2 * a * z - (q2 + u2) = B * t * (σ + 3 * x) :=
  Behrend4cRecord.CarryExclusion.lemma1_surplus_identity

theorem t2_lemma1_no_high_branch :
    ∀ D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int,
      0 ≤ q₁ + q₂ + q₃ → 0 ≤ p₁ + p₂ + p₃ →
      p₁ < y₁ → p₂ < y₂ → p₃ < y₃ →
      (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D →
      (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃) :=
  Behrend4cRecord.CarryExclusion.lemma1_no_high_branch

theorem t3_lemma1_children :
    ∀ g κ z₁ z₂ z₃ w₁ w₂ w₃ x₁ x₂ x₃ h'₁ h'₂ h'₃ : Int,
      z₁ + z₂ + z₃ = 0 → w₁ + w₂ + w₃ = 3 → 0 ≤ κ → x₁ + x₂ + x₃ ≤ 0 →
      (h'₁ = -(κ * x₁) ∨ (h'₁ = 0 ∧ 0 ≤ x₁)) →
      (h'₂ = -(κ * x₂) ∨ (h'₂ = 0 ∧ 0 ≤ x₂)) →
      (h'₃ = -(κ * x₃) ∨ (h'₃ = 0 ∧ 0 ≤ x₃)) →
      ((g * z₁ + 2 * w₁ - 2) + (g * z₂ + 2 * w₂ - 2) + (g * z₃ + 2 * w₃ - 2) = 0) ∧
      (0 ≤ h'₁ + h'₂ + h'₃) :=
  Behrend4cRecord.CarryExclusion.lemma1_low_children_invariants

theorem t4_lemma2_midpoint_carry :
    ∀ g κ q p z x yX yZ yY : Int,
      p < yX → p < yZ → yY < p + 9 → yX + yZ = 2 * yY - 12 →
      (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
      ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
      (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0) :=
  Behrend4cRecord.CarryExclusion.lemma2_midpoint_carry

theorem t5_lemma3_height_gap :
    ∀ wX wY wZ : Int,
      wX + wZ = 2 * wY + 4 → -1 < wY →
      0 < wX * wX + wZ * wZ - 2 * (wY * wY) :=
  Behrend4cRecord.CarryExclusion.lemma3_height_gap_pos

theorem t6_world_record_conversion :
    rlt qGuLam qLam ∧ rlt qTargetC4c qGuC4c ∧
    rlt (rmul (rof 8) lnInvLamUB) (rmul (rmul qTargetC4c qTargetC4c) ln2LB) ∧
    rlt (rmul (rof 8) lnInvLamUB) (rmul qTargetCnat qTargetCnat) := by
  dsimp only [rlt]
  decide

theorem t7_geometry_and_concavity :
    rlt (rmk 2 3) qA ∧ rlt qA (rmk 7 10) ∧
    rlt (rmk (-17) 100) qG ∧ rlt qG (rmk (-4) 25) ∧
    rlt (rof 0) qT ∧ rlt qT (rmk 11 1000) ∧
    rlt (rmk 229 200) (rred (rmul qB (rsub (rof 1) (rmul (rof 3) qT)))) ∧
    rlt qB (rmk 6 5) ∧
    req (rmul qR (rmul (rof 2) (rsub qB qG))) (rof 1) ∧
    rle qCChi (rmul qChiNeg (rmul (rof 4) (rsub qB qG))) ∧
    rle (rmul (rof 3) qCChi) (rmul qChiPos (rmul (rof 4) (rsub qB qG))) ∧
    rle (rmul qEpsM (radd (rmk 13 144) (rmul (rmul qR qR) (rmk 1 2)))) qMixedCoeff ∧
    rle (radd (rmul (rmul (rmul (rmk 108 100) (rof 3)) qB) qB) (rmk 18 100)) (rmk 475 100) ∧
    rlt (rmul (rmul (rmul qKappa (rsub (rmk 2 3) qR)) (rmk 1 4)) (rmk 1 2)) (rmk 1 4000) ∧
    rle (radd (rmk 475 (100 * 8 * 49152 * 49152)) (rmk 1 (4000 * 4 * 49152))) (rmul (rmk 3 20) (rsub qAux qLam)) ∧
    rlt (radd (rmul (rmk (-4) 5) (rmk 1 18)) (rmul (rmk 17 100) (rpow (rmk 2 5) 3))) (rmk (-1) 32) ∧
    rlt (rmul (rmul (rmul (rmk 6 16) qLam) qLam) qB) (rmul (rmul (rmul (rmk 27 4) qB) qB) (rsub (rmk 1 32) (rmk 1 200))) := by
  dsimp only [rlt, rle, req]
  decide

end Behrend4cRecord.Palomar
