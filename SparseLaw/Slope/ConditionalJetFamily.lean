module

public import SparseLaw.Slope.ConditionalJetFatou

@[expose] public section


/-! # One family on the closed interval, with degree-uniform bounds -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open Slightly Slightly.ConditionalJet Stationary.Tree AmplitudeEdge

variable {d : ℝ≥0} {D : ℝ} {hd : 1 < (d:ℝ)} {x y : ℝ}
  {Y Z : Forest Label → ℝ} {t r δ ε : ℝ}

/-- The two scalars are the coefficient of the product of raw sums and
the square of the conditional mean, respectively. -/
def Chosen (hd : 1 < (d:ℝ)) (D x : ℝ) (Y : Forest Label → ℝ) (t δ : ℝ) :=
  (x = 0 ∧ t = 0 ∧ δ = 0 ∧ (parameters hd).Initial Y) ∨
  ∃ T : Trial d D, x = T.w ∧ t = T.tilt ∧ δ = T.δ ∧ T.Realization Y

theorem choose_family (D : ℝ) (cap : 1 < D) :
    ∃ η > (0:ℝ), ∀ {d : ℝ≥0} (hd : 1 < (d:ℝ)), (d:ℝ) ≤ D →
      ∃ (Y : ℝ → Forest Label → ℝ) (t δ : ℝ → ℝ),
        ∀ x ∈ Icc 0 η, Chosen hd D x (Y x) (t x) (δ x) := by
  obtain ⟨r,p,h⟩ := selected_tree D cap
  have u := zero_lt_one.trans cap
  refine ⟨min r (1/(8*D)),by positivity,?_⟩
  intro d e b
  have a (x : ℝ) (k : x ∈ Icc 0 (min r (1/(8*D)))) : ∃ Y t δ, Chosen e D x Y t δ := by
    rcases k.1.eq_or_lt with w|w
    · obtain ⟨Z,m,i,j,n,v⟩ := (parameters e).realization
      exact ⟨Z,0,0,.inl ⟨w.symm,rfl,rfl,m,i,j,n,v⟩⟩
    obtain ⟨T,q⟩ := price_exists e b w (k.2.trans (min_le_right _ _))
    obtain ⟨Y,l,j⟩ := h T (q.trans_le (k.2.trans (min_le_left _ _)))
    exact ⟨Y,T.tilt,T.δ,.inr ⟨T,q.symm,rfl,rfl,l,j⟩⟩
  choose! Y t δ v using a
  exact ⟨Y,t,δ,v⟩

namespace Chosen

lemma data (A : Chosen hd D x Y t δ) :
    Measurable Y ∧ (∀ᵐ w ∂(parameters hd).env, 0 ≤ Y w) ∧
    (∫ w, Y w ∂(parameters hd).env) = 1 ∧
    Y =ᵐ[(parameters hd).env] (parameters hd).iterate x t Y := by
  rcases A with ⟨rfl,rfl,rfl,h⟩|⟨T,rfl,rfl,rfl,h⟩
  · exact ⟨h.meas,h.nn,h.mean,by rw [Parameters.at_zero]; exact h.eq⟩
  exact ⟨h.law.measurable,h.nn,h.mean,h.eq⟩

lemma moments (A : Chosen hd D x Y t δ) (u : (d:ℝ) ≤ D)
    {j : ℕ} (p : 0 < j) {M : ℝ} (m : 1 ≤ M) (h : ∀ T : Trial d D, moment T.Z j ≤ M) :
    MemLp Y j (parameters hd).env ∧ lpNorm Y j (parameters hd).env ≤ M := by
  rcases A with ⟨_,_,_,b⟩|⟨T,_,_,_,b⟩
  · exact initial_bound hd u b p m h
  exact ⟨b.mem j p,b.bound p m (h T)⟩

lemma scalars (D : ℝ) :
    ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ {d : ℝ≥0} {hd : 1 < (d:ℝ)} {x y Y Z t r δ ε},
      Chosen hd D x Y t δ → Chosen hd D y Z r ε → x ≤ η → y ≤ η →
      t ∈ Icc 0 (2*x) ∧ |t-r| ≤ K*|x-y| ∧ |δ-ε| ≤ K*|x-y| := by
  obtain ⟨v,p,_,_,e⟩ := trial_bounds D
  obtain ⟨a,q,L,l,g⟩ := uniform_tilt D
  obtain ⟨b,h,C,c,k⟩ := uniform_delta D
  let η := min v (min a b)
  let K := max (max L C) 2
  have kp : 2 ≤ K := le_max_right _ _
  have zero {d : ℝ≥0} (T : Trial d D) (s : T.w ≤ η) :
      T.tilt ∈ Icc 0 (2*T.w) ∧ T.tilt ≤ K*T.w ∧ T.δ ≤ K*T.w := by
    have u := (e T (s.trans (min_le_left _ _))).2.2.1
    have z := u.trans (mul_le_mul_of_nonneg_right kp T.wp.le)
    exact ⟨⟨T.tilt_bound.1,T.tilt_bound.2.trans u⟩,T.tilt_bound.2.trans z,z⟩
  refine ⟨η,by unfold η; positivity,K,by linarith,?_⟩
  intro d' hd' x y Y Z t r δ ε A B i j
  rcases A with ⟨rfl,rfl,rfl,_⟩|⟨T,rfl,rfl,rfl,_⟩ <;>
    rcases B with ⟨rfl,rfl,rfl,_⟩|⟨U,rfl,rfl,rfl,_⟩
  · simp
  · simpa [abs_of_nonneg U.tilt_bound.1,abs_of_pos U.dpow,abs_of_pos U.wp] using (zero U j).2
  · simpa [abs_of_nonneg T.tilt_bound.1,abs_of_pos T.dpow,abs_of_pos T.wp] using zero T i
  obtain ⟨i₁,i₂⟩ := le_min_iff.mp (le_min_iff.mp i).2
  obtain ⟨j₁,j₂⟩ := le_min_iff.mp (le_min_iff.mp j).2
  exact ⟨(zero T i).1,(g U T j₁ i₁).trans (mul_le_mul_of_nonneg_right
    ((le_max_left L C).trans (le_max_left _ _)) (abs_nonneg _)),
    (k U T j₂ i₂).trans (mul_le_mul_of_nonneg_right
      ((le_max_right L C).trans (le_max_left _ _)) (abs_nonneg _))⟩

end Chosen
end SparseLaw.Slope.Survival.Corner.Trial
