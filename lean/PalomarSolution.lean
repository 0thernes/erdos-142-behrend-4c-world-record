/-
PALOMAR SOLUTION FILE (`PalomarSolution.lean`) — Behrend4cRecord.
Discharges all 7 targets from `PalomarChallenge.lean` with byte-exact signatures,
zero `sorry`, zero `native_decide`, strictly constructive `[propext, Quot.sound]`.
-/
module

public import Behrend4cRecord.CarryExclusion

@[expose] public section

namespace Behrend4cRecord.Palomar

structure Q where
  num : Int
  den : Nat
  pos : 0 < den

def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

def qAdd (x y : Q) : Q :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def qSub (x y : Q) : Q :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def qMul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def qPow (x : Q) : Nat → Q
  | 0 => ofNat 1
  | n + 1 => qMul (qPow x n) x

def qReduce (x : Q) : Q :=
  let g := Nat.gcd x.num.natAbs x.den
  if hg : 0 < g then
    ⟨x.num / (g : Int), x.den / g, Nat.div_pos (Nat.le_of_dvd x.pos (Nat.gcd_dvd_right _ _)) hg⟩
  else x

def qEqv (x y : Q) : Prop := x.num * y.den = y.num * x.den
def qLe (x y : Q) : Prop := x.num * y.den ≤ y.num * x.den
def qLt (x y : Q) : Prop := x.num * y.den < y.num * x.den

def qA : Q := mkQ 49152 72464
def qB : Q := mkQ 49152 41404
def qG : Q := qReduce (qSub qB (qMul (ofNat 2) qA))
def qT : Q := qReduce (qMul (qMul (ofNat 440) qB) (mkQ 1 49152))
def qR : Q := mkQ 18116 49152
def qKappa : Q := mkQ 67 10000
def qLam : Q := mkQ 145129586 250000000
def qAux : Q := mkQ 580518355 1000000000
def qGuLam : Q := mkQ 14512951 25000000
def qCChi : Q := mkQ 9 40
def qChiNeg : Q := mkQ 4153 100000
def qChiPos : Q := mkQ 12457 100000
def qEpsM : Q := mkQ 1 500
def qMixedCoeff : Q := mkQ 317 1000000
def qTargetC4c : Q := mkQ 2505332615 1000000000
def qGuC4c : Q := mkQ 2505333822 1000000000
def qTargetCnat : Q := mkQ 2085826309 1000000000

def atanhGo (z2 : Q) : Nat → Nat → Q → Q → Q
  | 0, _, _, acc => acc
  | k + 1, j, cur, acc =>
      let term := qReduce (qMul (qMul (ofNat 2) cur) (mkQ 1 (2 * j + 1) (Nat.succ_pos _)))
      atanhGo z2 k (j + 1) (qReduce (qMul cur z2)) (qReduce (qAdd acc term))

def atanhPartial (z : Q) (m : Nat) : Q :=
  atanhGo (qReduce (qMul z z)) m 0 z (ofNat 0)

def zInvLam : Q := qReduce (qMul (qSub (ofNat 1) qLam) (mkQ 250000000 395129586))
def zTwo : Q := mkQ 1 3

def lnInvLamTail : Q :=
  let z := zInvLam
  let oneMinusZ2 := qReduce (qSub (ofNat 1) (qReduce (qMul z z)))
  let z21 := qReduce (qPow z 21)
  qReduce (qMul (qMul (qMul (ofNat 2) z21) (mkQ 1 21)) (mkQ oneMinusZ2.den oneMinusZ2.num.natAbs (by decide)))

def lnInvLamUB : Q := qReduce (qAdd (atanhPartial zInvLam 10) lnInvLamTail)
def ln2LB : Q := atanhPartial zTwo 10

private theorem qLt_decide {x y : Q} (h : decide (x.num * (y.den : Int) < y.num * (x.den : Int)) = true) : qLt x y := by
  unfold qLt; exact of_decide_eq_true h

private theorem qLe_decide {x y : Q} (h : decide (x.num * (y.den : Int) ≤ y.num * (x.den : Int)) = true) : qLe x y := by
  unfold qLe; exact of_decide_eq_true h

private theorem qEqv_decide {x y : Q} (h : decide (x.num * (y.den : Int) = y.num * (x.den : Int)) = true) : qEqv x y := by
  unfold qEqv; exact of_decide_eq_true h

theorem target_lemma1_surplus :
    ∀ a B t σ x : Int,
      let g := B - 2 * a
      let bt := B * (1 - 3 * t)
      let z := x + σ * t
      let q2 := -(g * σ * t)
      let u2 := (bt - g) * x
      2 * a * z - (q2 + u2) = B * t * (σ + 3 * x) :=
  Behrend4cRecord.CarryExclusion.lemma1_surplus_identity

theorem target_lemma1_no_high_branch :
    ∀ D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int,
      0 ≤ q₁ + q₂ + q₃ → 0 ≤ p₁ + p₂ + p₃ →
      p₁ < y₁ → p₂ < y₂ → p₃ < y₃ →
      (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D →
      (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃) :=
  Behrend4cRecord.CarryExclusion.lemma1_no_high_branch

theorem target_lemma1_children :
    ∀ g κ z₁ z₂ z₃ w₁ w₂ w₃ x₁ x₂ x₃ h'₁ h'₂ h'₃ : Int,
      z₁ + z₂ + z₃ = 0 → w₁ + w₂ + w₃ = 3 → 0 ≤ κ → x₁ + x₂ + x₃ ≤ 0 →
      (h'₁ = -(κ * x₁) ∨ (h'₁ = 0 ∧ 0 ≤ x₁)) →
      (h'₂ = -(κ * x₂) ∨ (h'₂ = 0 ∧ 0 ≤ x₂)) →
      (h'₃ = -(κ * x₃) ∨ (h'₃ = 0 ∧ 0 ≤ x₃)) →
      ((g * z₁ + 2 * w₁ - 2) + (g * z₂ + 2 * w₂ - 2) + (g * z₃ + 2 * w₃ - 2) = 0) ∧
      (0 ≤ h'₁ + h'₂ + h'₃) :=
  Behrend4cRecord.CarryExclusion.lemma1_low_children_invariants

theorem target_lemma2_midpoint_carry :
    ∀ g κ q p z x yX yZ yY : Int,
      p < yX → p < yZ → yY < p + 9 → yX + yZ = 2 * yY - 12 →
      (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
      ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
      (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0) :=
  Behrend4cRecord.CarryExclusion.lemma2_midpoint_carry

theorem target_lemma3_height_gap :
    ∀ wX wY wZ : Int,
      wX + wZ = 2 * wY + 4 → -1 < wY →
      0 < wX * wX + wZ * wZ - 2 * (wY * wY) :=
  Behrend4cRecord.CarryExclusion.lemma3_height_gap_pos

theorem target_world_record_conversion :
    qLt qGuLam qLam ∧ qLt qTargetC4c qGuC4c ∧
    qLt (qMul (ofNat 8) lnInvLamUB) (qMul (qMul qTargetC4c qTargetC4c) ln2LB) ∧
    qLt (qMul (ofNat 8) lnInvLamUB) (qMul qTargetCnat qTargetCnat) :=
  ⟨qLt_decide (by decide), qLt_decide (by decide),
   qLt_decide (by decide), qLt_decide (by decide)⟩

theorem target_geometry_and_concavity :
    qLt (mkQ 2 3) qA ∧ qLt qA (mkQ 7 10) ∧
    qLt (mkQ (-17) 100) qG ∧ qLt qG (mkQ (-4) 25) ∧
    qLt (ofNat 0) qT ∧ qLt qT (mkQ 11 1000) ∧
    qLt (mkQ 229 200) (qReduce (qMul qB (qSub (ofNat 1) (qMul (ofNat 3) qT)))) ∧
    qLt qB (mkQ 6 5) ∧
    qEqv (qMul qR (qMul (ofNat 2) (qSub qB qG))) (ofNat 1) ∧
    qLe qCChi (qMul qChiNeg (qMul (ofNat 4) (qSub qB qG))) ∧
    qLe (qMul (ofNat 3) qCChi) (qMul qChiPos (qMul (ofNat 4) (qSub qB qG))) ∧
    qLe (qMul qEpsM (qAdd (mkQ 13 144) (qMul (qMul qR qR) (mkQ 1 2)))) qMixedCoeff ∧
    qLe (qAdd (qMul (qMul (mkQ 108 100) (ofNat 3)) (qMul qB qB)) (mkQ 18 100)) (mkQ 475 100) ∧
    qLt (qMul (qMul (qMul qKappa (qSub (mkQ 2 3) qR)) (mkQ 1 4)) (mkQ 1 2)) (mkQ 1 4000) ∧
    qLe (qAdd (mkQ 475 (100 * 8 * 49152 * 49152)) (mkQ 1 (4000 * 4 * 49152))) (qMul (mkQ 3 20) (qSub qAux qLam)) ∧
    qLt (qAdd (qMul (mkQ (-4) 5) (mkQ 1 18)) (qMul (mkQ 17 100) (qPow (mkQ 2 5) 3))) (mkQ (-1) 32) ∧
    qLt (qMul (qMul (mkQ 6 16) (qMul qLam qLam)) qB) (qMul (qMul (mkQ 27 4) (qMul qB qB)) (qSub (mkQ 1 32) (mkQ 1 200))) :=
  ⟨qLt_decide (by decide), qLt_decide (by decide),
   qLt_decide (by decide), qLt_decide (by decide),
   qLt_decide (by decide), qLt_decide (by decide),
   qLt_decide (by decide), qLt_decide (by decide),
   qEqv_decide (by decide),
   qLe_decide (by decide), qLe_decide (by decide), qLe_decide (by decide),
   qLe_decide (by decide), qLt_decide (by decide),
   qLe_decide (by decide), qLt_decide (by decide), qLt_decide (by decide)⟩

end Behrend4cRecord.Palomar

end
