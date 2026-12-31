module

public import SparseLaw.Slope.Secant

@[expose] public section


/-! # Constructing a secant state from two rounded laws -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw Filter
open scoped NNReal

private lemma scale_into {lo hi F : ℝ} (b : Ball lo hi) (hf : 0 < F)
    {J : Jet} (hj : J.Bound F) : b.Has (J.scale (F/lo)⁻¹) := by
  have hp := b.env.pos
  intro x hx
  obtain ⟨a,c⟩ := hj x hx
  obtain ⟨r,s⟩ := b.env.lower x hx
  simp only [Jet.scale, abs_mul, inv_div, abs_of_pos (div_pos hp hf)]
  refine ⟨le_trans (mul_le_mul_of_nonneg_left a (div_pos hp hf).le) ?_,
    le_trans (mul_le_mul_of_nonneg_left c (div_pos hp hf).le) ?_⟩
  · rwa [← mul_assoc, div_mul_cancel₀ _ hf.ne']
  · rwa [div_mul_cancel₀ _ hf.ne']

private lemma sec_error {a b x y z h δ k e : ℝ} {Q P : FiniteLaw} {J : Jet}
    (hk : 0 < k) (hh : 0 < |h|) (he : 2*e ≤ δ*|h|)
    (ha : |x-a| ≤ e) (hb : |y-b| ≤ e) (ins : z-x = action Q P J) :
    |(b-a)/h - (y-z)/h - k*(action Q P (J.scale k⁻¹)/h)| ≤ δ := by
  rw [action_scale, ← mul_div_assoc, mul_inv_cancel_left₀ hk.ne', ← ins,
    ← sub_div, ← sub_div, abs_div, div_le_iff₀ hh]
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha,hb,he]

namespace Box
variable {d : ℝ≥0} {l u : ℝ} (B : Box d l u)

theorem build_state (D : ℝ) (hD : 1 ≤ D) :
    ∃ A K c : ℝ, 0 < A ∧ 0 < K ∧ 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ {q t v : ℝ}, q ∈ Set.Icc l u → t ∈ Set.Icc l u → v ∈ Set.Ioc 0 B.v₀ →
    t ≠ q → |t-q| ≤ c*δ → ∀ᶠ n : ℕ in atTop, ∀ L : ListParams n, L.d = (d:ℝ) →
    L.v = v → ∀ R₀ : FiniteLaw, disc R₀ (base L (law d n q v)) ≤ c*δ →
    disc (law d n q v) (law d n t v) ≤ D*|t-q| →
    Nonempty (State B q t v A K δ R₀) := by
  obtain ⟨F,hf,flux⟩ := fluxJet_bound B.hd B.lp (show 1 ≤ 1+B.C by linarith [B.hC])
  have dp := zero_lt_one.trans_le hD
  have cp := zero_lt_one.trans_le B.hC
  let c := min (B.r/D) (1/(1+B.C*(D+1)))
  have hc : 0 < c := lt_min (div_pos B.hr dp) (by positivity)
  refine ⟨B.hi*D,F/B.lo,c,mul_pos B.hip dp,div_pos hf B.lop,hc,?_⟩
  intro δ hδ hδ₁
  let ε := c*δ
  have ep : 0 < ε := mul_pos hc hδ
  have small : ε*(1+B.C*(D+1)) ≤ δ := by
    rw [show ε = c*δ from rfl, mul_right_comm]
    exact mul_le_of_le_one_left hδ.le ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
  have room : ε + B.C*(D*ε + ε) ≤ δ := by linarith only [small]
  have gap : ε ≤ δ := by
    exact le_trans (le_add_of_nonneg_right (by positivity)) room
  intro q t v hq ht hv ne hg
  have hh := abs_pos.mpr (sub_ne_zero.mpr ne)
  have tol := mul_pos hδ hh
  filter_upwards [eventually_ge_atTop B.n₀,
    tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const ep,
    (tendsto_const_div_atTop_nhds_zero_nat (2*B.M)).eventually_le_const tol,
    (tendsto_const_div_atTop_nhds_zero_nat (2*B.hi*B.M)).eventually_le_const tol]
    with n hn invn er ej
  intro L hL hLv R₀ ref lip
  let P := law d n q v
  let Q := law d n t v
  have qp := B.lp.trans_le hq.1
  have tp := B.lp.trans_le ht.1
  obtain ⟨_,mp,_,up,rp,ball,contract⟩ := B.estimate hn hq hv L hL hLv qp
  obtain ⟨_,mq,_,uq,rq,_⟩ := B.estimate hn ht hv L hL hLv tp
  have lv : L.v ≤ 1 := hLv.trans_le (hv.2.trans B.vt)
  have pq : disc P Q ≤ D*ε := lip.trans (mul_le_mul_of_nonneg_left hg dp.le)
  have near : disc P Q ≤ B.r := pq.trans (by
    rw [mul_comm]
    exact (le_div_iff₀ dp).mp ((mul_le_of_le_one_right hc.le hδ₁).trans (min_le_left _ _)))
  have close (T : FiniteLaw) (m : T.E (fun x => x^4) ≤ B.C)
      (r : disc (base L P) T ≤ B.C*(disc P Q + ε)) : Close B.C δ R₀ T :=
    ⟨m,(disc_triangle _ (base L P) _).trans ((add_le_add ref
      (r.trans (mul_le_mul_of_nonneg_left (add_le_add_left pq _) cp.le))).trans room)⟩
  have short (T : FiniteLaw) (m : T.E (fun x => x^4) ≤ B.C)
      (r : disc (base L P) T ≤ B.C*disc P Q) : Close B.C δ R₀ T :=
    close T m (r.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ep.le) cp.le))
  have lists (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      Close B.C δ R₀ (rest L (P.mix Q s hs)) ∧ Close B.C δ R₀ (mid (base L P) (base L Q)) := by
    obtain ⟨_,ms,mu,_,ds,du⟩ := B.input L hL lv P Q mp mq s hs
    exact ⟨close _ ms (ds.trans (mul_le_mul_of_nonneg_left (by gcongr) cp.le)), short _ mu du⟩
  have zero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have m := (B.input L hL lv Q Q mq mq 0 zero).1
  have r := (B.input L hL lv P Q mp mq 0 zero).2.2.2.1
  refine ⟨⟨hq.1,ht.1,ne,hg.trans gap,ball,base L Q,short _ m r,
    fun J => action Q P J / (t-q),?_,?_,?_⟩⟩
  · intro J hj
    rw [abs_div, div_le_iff₀ hh, mul_assoc]
    apply (action_le B.hip (ball.bound hj)).trans
    rw [disc_comm]
    exact mul_le_mul_of_nonneg_left lip B.hip.le
  · intro J hj
    obtain ⟨s,hs,change⟩ := Slope.update_change L P Q qp J
    obtain ⟨cs,cu⟩ := lists s hs
    refine ⟨_,_,cs,cu,?_⟩
    dsimp only
    have eq : H d q B.dp qp (rest L (P.mix Q s hs)) (mid (base L P) (base L Q)) J =
        H L.d q L.hd qp (rest L (P.mix Q s hs)) (mid (base L P) (base L Q)) J := by
      congr 1
      exact hL.symm
    rw [eq]
    refine ⟨contract Q mq near s hs J hj,?_⟩
    have a := (action_le B.hip (ball.bound hj)).trans (mul_le_mul_of_nonneg_left up B.hip.le)
    have b := (action_le B.hip (ball.bound hj)).trans (mul_le_mul_of_nonneg_left uq B.hip.le)
    rw [mul_div_assoc, mul_assoc] at ej
    exact sec_error B.ρp hh ej a b change
  · obtain ⟨s,hs,change⟩ := Slope.radial_change L P Q qp
    obtain ⟨cs,cu⟩ := lists s hs
    refine ⟨_,_,cs,cu,scale_into ball hf (flux q hq.1 _ _ cu.sq),?_⟩
    have eq : fluxJet d q B.dp qp (rest L (P.mix Q s hs)) (mid (base L P) (base L Q)) =
        fluxJet L.d q L.hd qp (rest L (P.mix Q s hs)) (mid (base L P) (base L Q)) := by
      congr 1
      exact hL.symm
    rw [mul_div_assoc] at er
    rw [eq]
    exact sec_error (div_pos hf B.lop) hh er rp rq change

end Box
end SparseLaw.Slope
