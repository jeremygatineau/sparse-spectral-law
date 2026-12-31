module

public import SparseLaw.Slope.TaylorLawFibre
public import SparseLaw.Slope.WindowComparison

@[expose] public section


/-! # One interval of inward coordinates and one inverse family

The anchor and final coordinate can move independently. The input
laws have a common degree and the anchor sets the operator price. -/
open MeasureTheory Set Real Filter Topology Metric
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak Survival Slightly SpectralEdge

def Fits (S : SegmentInput) (u v : PositiveWindow) :=
  (S.d:ℝ) = u.val.1 ∧ (S.p:ℝ) = 1-(u.val.1-1)*u.val.2 ∧
    S.a = u.marks ∧ S.b = v.marks

theorem inverse_region (w : PositiveWindow) :
    ∃ K : ℕ → ℝ, (∀ n, 0 < K n) ∧ ∀ᶠ z : PositiveWindow × PositiveWindow in 𝓝 (w,w),
      ∀ S : SegmentInput, Fits S z.1 z.2 → (S.lists.average S.hb S.ρ).Dual K := by
  have logs := ((PositiveWindow.continuous_logs.comp continuous_fst).tendsto (w,w)).prodMk_nhds
    ((PositiveWindow.continuous_logs.comp continuous_snd).tendsto (w,w))
  rcases w.property.1.eq_or_lt with e|e
  · obtain ⟨K,p,h⟩ := SegmentInput.adjoint_inverse w.property.2.1
    have l : Tendsto (fun z : PositiveWindow × PositiveWindow =>
        ((z.1.val.1,z.1.val.2),logLaw z.1.marks,logLaw z.2.marks)) (𝓝 (w,w))
        (𝓝 (SegmentInput.centre w.property.2.1)) := by
      have t := (continuous_subtype_val.comp continuous_fst).tendsto (w,w)
      simpa only [Function.comp_def,SegmentInput.centre,← w.face e.symm,e] using
        t.prodMk_nhds logs
    refine ⟨K,p,?_⟩
    filter_upwards [l.eventually h] with z a S m
    apply a S
    obtain ⟨d,q,r,s⟩ := m
    have f : 0 < z.1.val.1-1 := sub_pos.mpr (d ▸ S.hd)
    rw [SegmentInput.point,d,q,r,s,sub_sub_cancel,mul_div_cancel_left₀ _ f.ne']
  obtain ⟨K,p,h⟩ := supercritical_inverse (w.pos e) (w.price e)
  let X := fun z : PositiveWindow × PositiveWindow =>
    (z.1.val.1,1-(z.1.val.1-1)*z.1.val.2)
  have l : Tendsto (fun z : PositiveWindow × PositiveWindow =>
      (X z,logLaw z.1.marks,logLaw z.2.marks)) (𝓝 (w,w))
      (𝓝 (((w.d:ℝ),(w.price e:ℝ)),logLaw (liveLaw (w.pos e) (w.price e)),
        logLaw (liveLaw (w.pos e) (w.price e)))) := by
    rw [← w.above e,w.degree]
    exact ((show Continuous X by unfold X; fun_prop).tendsto (w,w)).prodMk_nhds logs
  refine ⟨K,p,?_⟩
  filter_upwards [l.eventually h] with z a S m
  have t : S.lists.location S.b = (X z,logLaw z.1.marks,logLaw z.2.marks) := by
    change (((S.d:ℝ),(S.p:ℝ)),logLaw S.a,logLaw S.b) = _
    rw [m.1,m.2.1,m.2.2.1,m.2.2.2]
  exact (a S.lists S.b S.hb t).2.2 S.ρ |>.2

def Region (w : PositiveWindow) (δ D B q : ℝ) (K : ℕ → ℝ) :=
  ∀ d : ℝ, 1 < d → |d-w.val.1| < δ →
    ∃ W : Fibre (ball w.val.2 δ) D B q K, (W.d:ℝ) = d

theorem region (w : PositiveWindow) :
    ∃ δ D B q : ℝ, ∃ K : ℕ → ℝ, 0 < δ ∧ (∀ n, 0 < K n) ∧ Region w δ D B q K := by
  classical
  obtain ⟨K,p,h⟩ := inverse_region w
  obtain ⟨ε,l,u⟩ := Metric.eventually_nhds_iff.mp h
  let D := w.val.1+1
  let q := (1-(w.val.1-1)*w.val.2)/2
  let B := D/q
  have b : 0 < q := half_pos (sub_pos.mpr w.property.2.2)
  have a : 0 < D := by unfold D; linarith [w.property.1]
  have m : 0 < B := div_pos a b
  have e : ∀ᶠ z : ℝ × ℝ in 𝓝 w.val,
      z.1 < D ∧ 0 < z.2 ∧ q < 1-(z.1-1)*z.2 := by
    have c : Continuous (fun z : ℝ × ℝ => 1-(z.1-1)*z.2) := by fun_prop
    exact ((continuous_fst.tendsto _).eventually (gt_mem_nhds (lt_add_one _))).and
      (((continuous_snd.tendsto _).eventually (lt_mem_nhds (show 0 < w.val.2 from w.property.2.1))).and
        ((c.tendsto _).eventually (lt_mem_nhds (by change q < 1-(w.val.1-1)*w.val.2; unfold q; linarith [w.property.2.2]))))
  obtain ⟨η,t,j⟩ := Metric.eventually_nhds_iff.mp e
  let δ := min ε η
  have r := lt_min l t
  refine ⟨δ,D,B,q,K,r,p,?_⟩
  intro d hd dd
  have f := Real.coe_toNNReal d (zero_lt_one.trans hd).le
  have z : 1 < (d.toNNReal:ℝ) := by rwa [f]
  have dist' (x : ℝ) (v : x ∈ ball w.val.2 δ) : dist (d,x) w.val < δ := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by rwa [Real.dist_eq],v⟩
  have good (x : ℝ) (v : x ∈ ball w.val.2 δ) := j (dist' x v |>.trans_le (min_le_right _ _))
  have cap : d < D := (good _ (mem_ball_self r)).1
  have g (x : ℝ) (v : x ∈ ball w.val.2 δ) : (d,x) ∈ interiorWindow :=
    ⟨hd.le,(good _ v).2.1,sub_pos.mp (b.trans (good _ v).2.2)⟩
  let price := fun x : ℝ => if v : x ∈ ball w.val.2 δ then
    (⟨1-(d-1)*x,sub_pos.mpr (g x v).2.2,sub_lt_self _ (mul_pos (sub_pos.mpr hd) (g x v).2.1)⟩ : Price)
    else ⟨1/2,by constructor <;> norm_num⟩
  have pr (x : ℝ) (v : x ∈ ball w.val.2 δ) : (price x:ℝ) = 1-(d-1)*x := by simp only [price,dite_eq_left v]
  refine ⟨⟨d.toNNReal,z,by rw [f]; exact cap.le,m,b,price,?_,?_,?_⟩,f⟩
  · intro x v
    rw [f,pr x v]; rfl
  · intro x v
    rw [f,Inward.interior,abs_of_pos (div_pos (sub_pos.mpr hd) m)]
    have c : (d-1)/B < q := (div_lt_iff₀ m).mpr (by rw [show B = D/q from rfl,mul_div_cancel₀ _ b.ne']; linarith)
    exact max_lt (c.trans (good x v).2.2) (good x v).2.2
  intro x v y o
  let X : PositiveWindow := ⟨(d,x),g x v⟩
  let Y : PositiveWindow := ⟨(d,y),g y o⟩
  have l : dist (X,Y) (w,w) < ε := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨(dist' x v).trans_le (min_le_left _ _),(dist' y o).trans_le (min_le_left _ _)⟩
  apply u l
  refine ⟨f,pr x v,?_,?_⟩
  · rw [X.above hd]
    change (selected z (price x)).live = _
    rw [selected_live,show price x = X.price hd from Subtype.ext (pr x v)]
    rfl
  · rw [Y.above hd]
    change (selected z (price y)).live = _
    rw [selected_live,show price y = Y.price hd from Subtype.ext (pr y o)]
    rfl

end SparseLaw.Slope.LogInsert.Nodes
