module

public import SparseLaw.MessageLaw.Conclude
public import SparseLaw.MessageLaw.ControlExistence
public import SparseLaw.MessageLaw.Region

@[expose] public section


/-! # Stability on a fixed band inside the edge

A single smooth neighborhood and one high moment bound suffice for both
marginals. The weight can depend on the width and price, through the
rounded stationary law, but never on the random matrix. -/

open Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.MessageLaw

private lemma disc_self (P : FiniteLaw) : disc P P = 0 :=
  le_antisymm (disc_le fun _ _ => by simp [action]) (disc_nonneg P P)

private lemma small_div {x y : ℝ} (hy : 0 < y) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → x/(n:ℝ) ≤ y :=
  eventually_atTop.mp ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0)).eventually (ge_mem_nhds hy))

/-- Quantitative stability, with constants uniform at arbitrarily small
positive widths, for empirical laws with a fixed high moment budget. -/
theorem prepare {d : ℝ≥0} {l u : ℝ} (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ)<l)
    (hlu : l ≤ u) (hu : u < 1) {k : ℕ} (hk : 4 ≤ k) {B : ℝ} (hB : 0 < B) :
    ∃ r C ρ : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∃ n₀ : ℕ, ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ n : ℕ, n₀ ≤ n →
        ∀ q ∈ Set.Icc l u, ∀ R : Rounded d q v n, ∀ L : ListParams n,
          L.d = (d:ℝ) → L.v = v →
          ∃ w : ℝ → ℝ, Stable d q v k B r C ρ L R.P w := by
  have dp := zero_lt_one.trans hd
  have lp := (one_div_pos.mpr dp).trans hl
  have up := lp.trans_le hlu
  obtain ⟨a,M,ha,hM,n₁,tree⟩ := uniform_reference hd hl up hu k
  obtain ⟨c,e,δ₁,hc,hc',he,he',hδ₁,n₂,small⟩ := region_small hd hl up hu
  let Z := max B M
  have BZ : B ≤ Z := le_max_left _ _
  have MZ : M ≤ Z := le_max_right _ _
  have pZ := hB.trans_le BZ
  obtain ⟨F,_,blend⟩ := blend_budget _ _ Z hd hk pZ
  obtain ⟨G,_,origin⟩ := base_budget _ _ Z hd hk pZ
  let J := max (1+Z) (max F G)
  have bJ : 1+Z ≤ J := le_max_left _ _
  have j₁ : F ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have j₂ : G ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  have j₀ := MZ.trans ((le_add_of_nonneg_left zero_le_one).trans bJ)
  let D : Bounds := ⟨d,l,min c a,e,J,hd,hl,hlu.trans_lt hu,lt_min hc ha,
    (min_le_left _ _).trans hc',he,he',hM.trans j₀⟩
  obtain ⟨H,_,pick⟩ := D.control
  obtain ⟨m,δ₂,hm,hδ₂,n₃,large⟩ := region_large hd hl up hu H
  obtain ⟨C⟩ := pick m hm
  obtain ⟨δ,hδ,ok⟩ := C.admissible
  obtain ⟨K,hK,finish⟩ := C.conclude ok hM
  obtain ⟨T,hT,change⟩ := blend_disc _ D.M hd D.Mp
  let ε := min δ (min δ₁ δ₂)
  have hε : 0 < ε := lt_min hδ (lt_min hδ₁ hδ₂)
  let r := min 1 (ε/(2*T))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have er := (le_div_iff₀ (by positivity : 0 < 2*T)).mp
    (show r ≤ ε/(2*T) from min_le_right _ _)
  obtain ⟨n₄,nr⟩ := small_div (x := 1) hr
  obtain ⟨n₅,nd⟩ := small_div (x := M) hδ
  refine ⟨r,K,C.ρ,hr,min_le_left _ _,hK,C.ρpos,C.ρlt,n₁+n₂+n₃+n₄+n₅,?_⟩
  filter_upwards [tree,small,large,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with v vt vs vl (v1 : v < 1)
  intro n hn q hq R L ld lv
  have pq := lp.trans_le hq.1
  have w := lv.trans_le v1.le
  obtain ⟨lo,hi,two,mom,second,-,-,approx,residual,rad⟩ :=
    vt n (by omega) q hq R L ld lv pq
  have z := mom.trans MZ
  have sm (S : FiniteLaw) (ds : disc (base L R.P) S ≤ δ₁) :
      S.E (fun x => Loss.ind (x ≤ D.c)) ≤ D.e := by
    refine (S.mono fun x _ => Loss.ind_mono (fun h => le_trans h
      (show D.c ≤ c from min_le_left _ _))).trans ?_
    exact vs n (by omega) q hq R L ld lv S ds
  obtain ⟨o₁,o₂,o₄⟩ := origin L ld w R.P z
  have ref : Center D q L R.P δ := ⟨ld,w,hq.1,hq.2.trans hu.le,
    ⟨(min_le_right _ _).trans lo,hi.trans j₀,two.trans j₀⟩,
    ⟨o₁.trans j₂,o₂.trans j₂,o₄.trans j₂, sm _ (by rw [disc_self]; exact hδ₁.le)⟩,
    residual.trans (nd n (by omega))⟩
  refine finish ref ld lv ?_ approx second residual rad
  intro X hx
  have xk := hx.budget.trans BZ
  have x₂ : (X.law L).E (fun x => x^2) ≤ D.M :=
    (lower_moment (by omega : 2 ≤ k) xk).trans bJ
  refine ⟨x₂,?_⟩
  intro s hs
  let S := X.mix L R.P s hs
  have t : disc (base L R.P) S ≤ ε := by
    rw [disc_comm]
    refine (change L ld w R.P X.X X.nn ref.mark.second x₂ s hs).trans ?_
    have b := add_le_add hx.close (nr n (by omega))
    exact (mul_le_mul_of_nonneg_left b hT.le).trans (by linarith only [er])
  obtain ⟨t₀,t₁,t₂⟩ := show disc (base L R.P) S ≤ δ ∧ disc (base L R.P) S ≤ δ₁ ∧
      disc (base L R.P) S ≤ δ₂ from by simpa [ε, le_min_iff] using t
  obtain ⟨s₁,s₂,s₄⟩ := blend L ld w R.P z X xk s hs
  exact ⟨⟨s₁.trans j₁,s₂.trans j₁,s₄.trans j₁,sm _ t₁⟩,vl n (by omega) q hq R L ld lv S t₂,t₀⟩

end SparseLaw.MessageLaw
