module

public import SparseLaw.Slope.ConditionalJetEndpoint
public import SparseLaw.Slope.ConditionalJetTilt
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # All moments at zero and the selected law from inside

The L² comparison identifies the limit before Fatou is used at any
higher exponent. Thus the zero-width construction needs no a priori
moments beyond the second.
-/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open Slightly Slightly.ConditionalJet Stationary.Tree AmplitudeEdge

variable {d : ℝ≥0} {D : ℝ}

structure Realization (T : Trial d D) (Y : Forest Label → ℝ) : Prop where
  law : MeasurePreserving Y T.params.env T.Z.law
  eq : Y =ᵐ[T.params.env] T.params.iterate T.w T.tilt Y

namespace Realization
variable {T : Trial d D} {Y : Forest Label → ℝ} (R : Realization T Y)
include R

lemma nn : ∀ᵐ z ∂T.params.env, 0 ≤ Y z :=
  R.law.quasiMeasurePreserving.ae (T.xp.active.mono fun _ h => h.le)

lemma mean : (∫ z, Y z ∂T.params.env) = 1 := by
  have h := T.unit
  rw [one,← R.law.map_eq,integral_map R.law.aemeasurable (by fun_prop)] at h
  exact h

lemma mem (p : ℕ) (h : 0 < p) : MemLp Y p T.params.env :=
  (T.zm.lp h.ne').comp_measurePreserving R.law

lemma bound {p : ℕ} (h : 0 < p) {M : ℝ} (m : 1 ≤ M) (b : moment T.Z p ≤ M) :
    lpNorm Y p T.params.env ≤ M := by
  refine le_of_pow_le_pow_left₀ h.ne' (zero_le_one.trans m) ?_
  rw [lpNorm_pow h.ne' R.law.measurable.aestronglyMeasurable]
  have a : (∫ z, |Y z|^p ∂T.params.env) = moment T.Z p := by
    unfold moment
    rw [← R.law.map_eq,integral_map R.law.aemeasurable (by fun_prop)]
    exact integral_congr_ae (R.nn.mono fun z hz => by simp only [abs_of_nonneg hz])
  exact a.trans_le (b.trans (le_self_pow₀ m h.ne'))

end Realization

def parameters (hd : 1 < (d:ℝ)) : Parameters where
  d := d
  s := s d
  hd := hd
  hs := sp hd
  eq := by
    unfold s
    rw [show -((d:ℝ)*(1-chi d)) = (d:ℝ)*(chi d-1) by ring,← (chi_spec hd).2.1]

lemma price_exists (hd : 1 < (d:ℝ)) (upper : (d:ℝ) ≤ D) {x : ℝ}
    (p : 0 < x) (h : x ≤ 1/(8*D)) : ∃ T : Trial d D, T.w = x := by
  have u := hd.trans_le upper
  have l : x < 1 := h.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  have b := (mul_le_of_le_one_left p.le (sl hd)).trans_lt l
  let q : Price := ⟨1-s d*x,sub_pos.mpr b,sub_lt_self _ (mul_pos (sp hd) p)⟩
  have e : (1-(q:ℝ))/(1-chi d) = x := by
    change (1-(1-s d*x))/s d = x
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ (sp hd).ne']
  exact ⟨⟨hd,upper,q,e.trans_le h⟩,e⟩

theorem initial_limit (hd : 1 < (d:ℝ)) (upper : (d:ℝ) ≤ D)
    {Z : Forest Label → ℝ} (b : (parameters hd).Initial Z) :
    ∃ (T : ℕ → Trial d D) (Y : ℕ → Forest Label → ℝ),
      (∀ i, (T i).Realization (Y i)) ∧ Tendsto (fun i => (T i).w) atTop (𝓝 0) ∧
      TendstoInMeasure (parameters hd).env Y atTop Z := by
  have cap := hd.trans_le upper
  have dp := zero_lt_one.trans cap
  obtain ⟨r,rp,h⟩ := selected_tree D cap
  obtain ⟨δ,p,_,_,k⟩ := trial_bounds D
  obtain ⟨M,m,C⟩ := uniform D 4
  have e := Real.coe_toNNReal D dp.le
  obtain ⟨L,_,a⟩ := Parameters.endpoint D.toNNReal (by rwa [e]) m
  let η := min (min r δ) (1/(8*D))
  have ηp : 0 < η := by unfold η; positivity
  obtain ⟨x,hx,l⟩ := mem_closure_iff_seq_limit.mp (show (0:ℝ) ∈ closure (Ioo 0 η) by
    rw [closure_Ioo ηp.ne]; exact left_mem_Icc.mpr ηp.le)
  choose T eq using fun i => price_exists hd upper (hx i).1
    ((hx i).2.le.trans (min_le_right _ _))
  have small (i) : (T i).w ≤ r ∧ (T i).w ≤ δ :=
    le_min_iff.mp ((eq i).trans_le ((hx i).2.le.trans (min_le_left _ _)))
  choose Y A B using fun i => h (T i) (small i).1
  have R (i) : (T i).Realization (Y i) := ⟨A i,B i⟩
  have t : Tendsto (fun i => (T i).w) atTop (𝓝 0) := l.congr fun i => (eq i).symm
  refine ⟨T,Y,R,t,tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_⟩
  have z := ENNReal.tendsto_ofReal (t.const_mul L)
  rw [mul_zero,ENNReal.ofReal_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z (fun _ => bot_le) ?_
  intro i
  have m2 : MemLp (Y i) 2 (parameters hd).env := by simpa using! (R i).mem 2 (by omega)
  dsimp only
  rw [← ofReal_lpNorm (m2.sub b.mem)]
  apply ENNReal.ofReal_le_ofReal
  exact a (T i).params (by rw [e]; exact upper) (T i).w
    ⟨(T i).wp.le,by rw [e]; exact (T i).small⟩ (T i).tilt
    ⟨(T i).tilt_bound.1,(T i).tilt_bound.2.trans (k (T i) (small i).2).2.2.1⟩
    (Y i) Z b (A i).measurable (R i).nn (R i).mean (B i)
    ((R i).mem _ (by omega)) ((R i).bound (by omega) m (C (T i)).2)

theorem initial_bound (hd : 1 < (d:ℝ)) (upper : (d:ℝ) ≤ D)
    {Z : Forest Label → ℝ} (b : (parameters hd).Initial Z) {j : ℕ} (p : 0 < j)
    {M : ℝ} (m : 1 ≤ M) (h : ∀ T : Trial d D, moment T.Z j ≤ M) :
    MemLp Z j (parameters hd).env ∧ lpNorm Z j (parameters hd).env ≤ M := by
  obtain ⟨T,Y,R,_,l⟩ := initial_limit hd upper b
  have a : eLpNorm Z j (parameters hd).env ≤ ENNReal.ofReal M := by
    apply eLpNorm_le_of_tendstoInMeasure _ l (fun i => (R i).law.measurable.aestronglyMeasurable)
    filter_upwards with i
    have k := ENNReal.ofReal_le_ofReal ((R i).bound p m (h (T i)))
    rwa [ofReal_lpNorm ((R i).mem j p)] at k
  exact ⟨a.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top a).trans_eq (ENNReal.toReal_ofReal
      (zero_le_one.trans m))⟩

end SparseLaw.Slope.Survival.Corner.Trial
