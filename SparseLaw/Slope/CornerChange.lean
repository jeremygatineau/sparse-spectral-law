module

public import SparseLaw.Slope.CornerCentered

@[expose] public section


/-! # Compare the two normalized updates before taking the second moment -/
open MeasureTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open PoissonLaw
variable {d : ℝ≥0} {D : ℝ} (T : Bool → Trial d D)
def h := |(T true).w-(T false).w|
def z := max (T true).w (T false).w
def B := |(T true).δ-(T false).δ|
def lead := (T true).q.val⁻¹
lemma hp : 0 ≤ h T := abs_nonneg _
lemma zp : 0 < z T := (T true).wp.trans_le (le_max_left _ _)
lemma bp : 0 ≤ B T := abs_nonneg _
lemma lead_pos : 0 ≤ lead T := (inv_pos.mpr (T true).qp).le
lemma lead_bound : lead T ≤ 2 := by
  rw [lead,inv_le_iff_one_le_mul₀ (T true).qp]
  linarith only [(T true).half]

def out (i : Bool) (p : Vec × Vec) := (T i).F (p.1 i,p.2 i)
def gap (p : Vec × Vec) := out T true p - out T false p
def off (v : Vec) := gap T (0,v)
lemma out_meas (i : Bool) : Measurable (out T i) := (T i).mf.comp (by fun_prop)
lemma gap_meas : Measurable (gap T) := (out_meas _ _).sub (out_meas _ _)
lemma off_meas : Measurable (off T) := (gap_meas _).comp (by fun_prop)
lemma price_gap : |((T true).q:ℝ)-(T false).q| = s d*h T := by
  rw [(T true).price,(T false).price,sub_sub_sub_cancel_left,← mul_sub,abs_mul,
    abs_of_pos (Trial.sp (T true).hd),abs_sub_comm]
  rfl

lemma first_input {p u v w : ℝ} (a : 0 < p) (b : 0 ≤ u) (i : 0 ≤ v) (j : 0 ≤ w) :
    |w/(p+u*w)-v/(p+u*v)| ≤ p⁻¹*|w-v| := by
  rw [show w/(p+u*w)-v/(p+u*v) = p/((p+u*w)*(p+u*v))*(w-v) by field_simp; ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ p/((p+u*w)*(p+u*v)))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ a]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity)) a.le (by positivity)

lemma change {u v : Vec} (p : ∀ i, 0 ≤ u i) (q : ∀ i, 0 ≤ v i) :
    |gap T (u,v)| ≤ lead T*|Δ v| +
      4*(s d*h T*v false + ((T true).δ * |Δ u| + B T*u false)*(v false)^2) := by
  let X := T false
  let Y := T true
  let A := (X.q:ℝ)+X.δ*u false*v false
  let C := (Y.q:ℝ)+Y.δ*u true*v false
  have a := X.dpow
  have b := Y.dpow
  have i := p false
  have j := p true
  have l := q false
  have r := q true
  have m : 1/2 ≤ A := X.half.trans (le_add_of_nonneg_right (by positivity))
  have n : 1/2 ≤ C := Y.half.trans (le_add_of_nonneg_right (by positivity))
  have aa : 0 < A := lt_of_lt_of_le (by norm_num) m
  have cc : 0 < C := lt_of_lt_of_le (by norm_num) n
  have e : |C-A| ≤ s d*h T + (Y.δ*|Δ u| + B T*u false)*v false := by
    have w := price_gap T
    rw [show C-A = ((Y.q:ℝ)-X.q) + (Y.δ*Δ u + (Y.δ-X.δ)*u false)*v false by
      unfold C A; rw [delta]; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg l]
    refine add_le_add w.le (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) l)
    rw [abs_mul,abs_mul,abs_of_pos b,abs_of_nonneg i]
    exact le_rfl
  refine (abs_sub_le _ (v false / C) _).trans
    (add_le_add (first_input Y.qp (mul_nonneg b.le j) l r) ?_)
  change |v false/C - v false/A| ≤ _
  rw [show v false/C-v false/A = (C-A)*v false/(-(A*C)) by field_simp; ring,
    abs_div,abs_mul,abs_neg,abs_of_pos (mul_pos aa cc),abs_of_nonneg l]
  have t : (1:ℝ)/4 ≤ A*C := by
    exact (by norm_num : (1:ℝ)/4 ≤ 1/2*(1/2)).trans (mul_le_mul m n (by norm_num) aa.le)
  exact (div_le_div₀ (mul_nonneg ((abs_nonneg _).trans e) l)
    (mul_le_mul_of_nonneg_right e l) (by norm_num) t).trans_eq (by ring)

lemma off_bound {v : Vec} (p : ∀ i, 0 ≤ v i) :
    |off T v| ≤ lead T*|Δ v| + 4*(s d*h T*v false) := by
  simpa only [off,Pi.zero_apply,map_zero,abs_zero,mul_zero,add_zero,zero_mul] using
    change T (u := 0) (fun _ => le_rfl) p

end SparseLaw.Slope.Survival.Corner
