module

public import SparseLaw.Slope.CornerUniform
public import SparseLaw.Slope.ConditionalJetSelected

@[expose] public section


/-! # Lipschitz dependence of the selected amplitude in the raw-sum convention -/
open MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner

namespace Trial
variable {d : ℝ≥0} {D : ℝ}

lemma denom (T : Trial d D) : 1 ≤ (d:ℝ)^2*T.q := by
  rw [sq,mul_assoc,mul_comm (d:ℝ) (T.q:ℝ)]
  exact one_le_mul_of_one_le_of_one_le T.hd.le ((div_lt_iff₀ T.dp).mp T.high).le

lemma tilt_diff (X Y : Trial d D) :
    |Y.tilt-X.tilt| ≤ |Y.δ-X.δ| + X.δ*(D^2*|Y.w-X.w|) := by
  let A := (d:ℝ)^2*X.q
  let B := (d:ℝ)^2*Y.q
  have a : 1 ≤ A := X.denom
  have b : 1 ≤ B := Y.denom
  have p := zero_lt_one.trans_le a
  have q := zero_lt_one.trans_le b
  have v : |A-B| ≤ D^2*|Y.w-X.w| := by
    have e : A-B = (d:ℝ)^2*s d*(Y.w-X.w) := by
      unfold A B
      rw [X.price,Y.price]
      ring
    have t := Trial.sp X.hd
    rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^2*s d)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (sq_nonneg _) (Trial.sl X.hd)).trans
        (pow_le_pow_left₀ X.dp.le X.upper _)) (abs_nonneg _)
  have e : Y.tilt-X.tilt = (Y.δ-X.δ)/B + X.δ*(A-B)/(A*B) := by
    change Y.δ/B-X.δ/A = _
    field_simp
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_mul X.δ,abs_of_pos X.dpow,abs_of_pos q,abs_of_pos (mul_pos p q)]
  exact add_le_add (div_le_self (abs_nonneg _) b)
    ((div_le_self (mul_nonneg X.dpow.le (abs_nonneg _)) (one_le_mul_of_one_le_of_one_le a b)).trans
      (mul_le_mul_of_nonneg_left v X.dpow.le))

theorem uniform_tilt (D : ℝ) :
    ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ {d : ℝ≥0} (X Y : Trial d D),
      X.w ≤ η → Y.w ≤ η → |Y.tilt-X.tilt| ≤ K*|Y.w-X.w| := by
  obtain ⟨r,p,K,q,h⟩ := uniform_delta D
  obtain ⟨u,l,_,_,b⟩ := trial_bounds D
  refine ⟨min (min r u) (1/2),by positivity,K+D^2,by positivity,?_⟩
  intro d X Y x y
  obtain ⟨⟨a,c⟩,j⟩ := (show (X.w ≤ r ∧ X.w ≤ u) ∧ X.w ≤ 1/2 by simpa using x)
  have g : X.δ ≤ 1 := by linarith only [(b X c).2.2.1,j]
  rw [add_mul]
  exact (tilt_diff X Y).trans (add_le_add (h X Y a
    ((le_min_iff.mp (le_min_iff.mp y).1).1)) (mul_le_of_le_one_left (by positivity) g))

end Trial
end SparseLaw.Slope.Survival.Corner
