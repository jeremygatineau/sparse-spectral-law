module

public import SparseLaw.Slope.PoissonInverse

@[expose] public section


/-! # Replace the live law, thin the count and change the divisor

At fixed reference degree d, thin its original Poisson count with
probability d′s′/d. This is possible locally since s < 1. A change
of the divisor translates the positive log sum and keeps zero fixed.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival
local notation "E" => ENNReal.ofReal

def attach (s : ℝ) (h : s ∈ Ioc (0:ℝ) 1) (z : RealLaw) : RealLaw :=
  blend ⟨Measure.dirac 0,inferInstance⟩ z ⟨s,h.1.le,h.2⟩

lemma attach_split {z : RealLaw} (a : ∀ᵐ x ∂z.law, 0 < x) {s : ℝ} (h : s ∈ Ioc (0:ℝ) 1) :
    Split s (attach s h z) z := ⟨h.1,h.2,a,rfl⟩

lemma split_cost {a b x y : RealLaw} {s r e : ℝ} (i : Split r a x)
    (j : Split s b y) (h : Close x.law y.law e) : Close a.law b.law (2*|r-s| + s*e) := by
  intro K k f m b l
  have bound (z : RealLaw) (t : ∀ᵐ v ∂z.law, 0 < v) :
      |∫ v, f v ∂z.law| ≤ K :=
    (norm_integral_le_of_norm_le_const (μ := z.law) (f := f) (C := K)
      (t.mono fun _ v => b _ v.le)).trans_eq (by simp)
  have split' {z u : RealLaw} {w : ℝ} (a : Split w z u) :
      (∫ v, f v ∂z.law) = (1-w)*f 0 + w*(∫ v, f v ∂u.law) := by
    have g : Integrable f u.law := .of_bound m.aestronglyMeasurable K
      (a.active.mono fun _ v => b _ v.le)
    rw [a.law,integral_add_measure ((integrable_dirac (f := f) (by simp)).smul_measure
      ENNReal.ofReal_ne_top) (g.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr a.le),
      ENNReal.toReal_ofReal a.pos.le,integral_dirac,smul_eq_mul,smul_eq_mul]
  rw [split' i,split' j]
  have t (X Y : ℝ) : (1-r)*f 0+r*X-((1-s)*f 0+s*Y) = (r-s)*(X-f 0)+s*(X-Y) := by ring
  rw [t]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos j.pos]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (bound _ i.active) (b 0 le_rfl))) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h k f m b l) j.pos.le)).trans_eq (by ring)

namespace Lists
variable (D L : Lists)

def rate := (D.d:ℝ)*D.s/L.d
lemma rate_pos : 0 < D.rate L := div_pos (mul_pos D.dp D.hs) L.dp

lemma fixed_count (l : D.rate L ≤ 1) :
    let h : D.rate L ∈ Ioc (0:ℝ) 1 := ⟨D.rate_pos L,l⟩
    (mixture L.d 0 (attach (D.rate L) h D.z)).law =
      (compound (D.d*D.s.toNNReal) L.d 0 D.z).law := by
  have r : L.d*(D.rate L).toNNReal = D.d*D.s.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_mul,Real.coe_toNNReal _ (D.rate_pos L).le,
      Real.coe_toNNReal _ D.hs.le,rate,mul_div_cancel₀ _ L.dp.ne']
  dsimp only
  rw [(attach_split D.live ⟨D.rate_pos L,l⟩).thin,r]

def divisor (x : ℝ) := x/((D.d:ℝ)/L.d)
lemma divisor_map :
    (compound (D.d*D.s.toNNReal) L.d 0 D.z).law.map (D.divisor L) = D.inputs := by
  have m : Measurable (D.divisor L) := by unfold divisor; fun_prop
  have h (n : ℕ) : D.divisor L ∘ inputSum L.d 0 n = inputSum D.d 0 n := by
    funext w
    simp only [Function.comp_apply,inputSum,PoissonMoments.input,zero_add,divisor]
    have a := D.dp
    have b := L.dp
    field_simp
  rw [inputs,compound,compound,Measure.map_sum m.aemeasurable]
  congr 1
  funext n
  rw [block,Measure.map_smul _ m.aemeasurable,Measure.map_map m (measurable_inputSum _ _ _),h]
  rfl

lemma divisor_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ∀ᵐ x ∂μ, 0 ≤ x) :
    Close (μ.map (D.divisor L)) μ |log ((D.d:ℝ)/L.d)| := by
  intro K k f m b l
  have g : Measurable (D.divisor L) := by unfold divisor; fun_prop
  have a := div_pos D.dp L.dp
  have i : Integrable f μ := .of_bound m.aestronglyMeasurable K (p.mono b)
  have j : Integrable (fun v => f (D.divisor L v)) μ :=
    .of_bound (m.comp g).aestronglyMeasurable K (p.mono fun _ t => b _ (div_nonneg t a.le))
  rw [integral_map g.aemeasurable m.aestronglyMeasurable,← integral_sub j i,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := K*|log ((D.d:ℝ)/L.d)|) ?_).trans_eq (by simp)
  filter_upwards [p] with x t
  have r := Rel.exp_pair (x := log ((D.d:ℝ)/L.d)) (y := 0) le_rfl
  rw [exp_log a,exp_zero,sub_zero] at r
  have e := (Rel.refl le_rfl t).div r a one_pos
  rw [zero_add,div_one] at e
  exact l _ (abs_nonneg _) _ _ e

theorem sum_cost {e : ℝ} (j : Close D.z.law L.z.law e) (h : D.rate L ≤ 1) :
    Close D.inputs L.inputs
      (|log ((D.d:ℝ)/L.d)| + (2*|D.d*D.s-L.d*L.s|+L.d*L.s*e)) := by
  let m := attach (D.rate L) ⟨D.rate_pos L,h⟩ D.z
  have g : ∀ᵐ x ∂m.law, 0 ≤ x :=
    ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,
      Measure.ae_smul_measure (D.live.mono fun _ t => t.le) _⟩
  have a : Close _ _ _ := D.divisor_cost L _ (input_nn L.d le_rfl g)
  have b : Close _ _ _ := Close.input (split_cost (attach_split D.live ⟨D.rate_pos L,h⟩) L.split j)
    L.dp g L.full_nn
  have c : (L.d:ℝ)*|D.rate L-L.s| = |D.d*D.s-L.d*L.s| := by
    rw [← abs_of_pos L.dp,← abs_mul,abs_of_pos L.dp,mul_sub,rate,mul_div_cancel₀ _ L.dp.ne']
  have v : Close _ _ _ := a.trans b
  rw [show (mixture L.d 0 m).law = _ from D.fixed_count L h,D.divisor_map,
    L.split.thin] at v
  apply Close.mono (μ := D.inputs) (ν := L.inputs) v
  linarith only [c]

end Lists
end SparseLaw.Slope.LogInsert
