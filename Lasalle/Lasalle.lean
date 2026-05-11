import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.RCLike.TangentCone
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

open Filter Topology

set_option linter.unusedSectionVars false



-- Theorems which might be useful to add to Mathlib

-- Extends result to compact sets regardless of convexity
theorem ContDiffOn.exists_lipschitzOnWith' {E : Type u_4} {F : Type u_5}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f s) (hn : n ≠ 0) (hs : IsCompact s) :
    ∃ (K : NNReal), LipschitzOnWith K f s := by sorry

-- Extends local Picard-Lindelof to Set.Ici 0
-- Required additional hypotheses: K must be compact and invariant wrt all integral curves starting in K
theorem IsPicardLindelof.exists_hasDerivAt_lipschitzWith
    {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {s : Set E} (hs : IsCompact s) {f : E → E} (hf : ContDiffOn ℝ 1 f s)
      (hi : ∀ α : ℝ → E, α 0 ∈ s → IsIntegralCurveOn α (Function.const ℝ f) (Set.Ici 0) → ∀ t : ℝ, 0 ≤ t → α t ∈ s) :
    ∃ sol : E → ℝ → E, ∀ x ∈ s,
      sol x 0 = x
        ∧ ∃ nε < (0 : ℝ), IsIntegralCurveOn (sol x) (Function.const ℝ f) (Set.Ioi nε)
        ∧ ∃ L' : NNReal, ∀ t : ℝ, 0 ≤ t → LipschitzOnWith L' (fun (x : E) => sol x t) s := by sorry

-- Two functions that are eventually equal must Tendsto atTop together
theorem tendsto_atTop_of_eventually_eq {X : Type u} [TopologicalSpace X]
    {α : Type u_1} [LinearOrder α] [Nonempty α]
    {l: Filter X} {f g : α → X}
    (h : EventuallyEq atTop f g) (h' : Filter.Tendsto f Filter.atTop l) :
    Filter.Tendsto g Filter.atTop l := by
  rewrite [EventuallyEq, eventually_atTop] at h
  obtain ⟨a, ha⟩ := h
  rewrite [tendsto_atTop'] at h'
  rewrite [tendsto_atTop']
  intro s s_mem_l
  obtain ⟨a', ha'⟩ := h' s s_mem_l
  use (max a a')
  intro b b_def
  simp at b_def
  specialize ha b b_def.left
  specialize ha' b b_def.right
  simp [←ha, ha']

-- Extends antitone Tendsto atTop results from globally antitone to eventually antitone
theorem tendsto_atTop_of_antitoneOn_Ici {ι : Type u_3} {α : Type u_4}
    [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace α] [ConditionallyCompleteLinearOrder α] [OrderTopology α]
    {f : ι → α} {i : ι} (h_mono : AntitoneOn f (Set.Ici i)) :
    Filter.Tendsto f Filter.atTop Filter.atBot ∨ ∃ (l : α), Filter.Tendsto f Filter.atTop (nhds l) := by
  let f' := fun (x : ι) => f (max x i)
  have f'_antitone : Antitone f' := by
    intro x y x_le_y
    simp [f']
    by_cases hx : x ≤ i
    · by_cases hy : y ≤ i
      · simp [hx, hy]
      · have y_ge_i := le_of_not_ge hy
        simp [hx, y_ge_i]
        apply h_mono
        · simp
        · simp [y_ge_i]
        · exact y_ge_i
    · have x_ge_i := le_of_not_ge hx
      have y_ge_i := le_trans x_ge_i x_le_y
      simp [x_ge_i, y_ge_i]
      apply h_mono x_ge_i y_ge_i x_le_y
  have f'_eventually_eq_f : EventuallyEq atTop f' f := by
    simp [EventuallyEq]
    use i
    intro x x_large
    simp [f', x_large]
  obtain f_to_inf | f_converges := tendsto_atTop_of_antitone f'_antitone
  · left
    apply tendsto_atTop_of_eventually_eq f'_eventually_eq_f f_to_inf
  · right
    obtain ⟨l, f_to_l⟩ := f_converges
    use l
    apply tendsto_atTop_of_eventually_eq f'_eventually_eq_f f_to_l

-- Tendsto atTop nhds says there exists a (unique) limit point,
-- so any MapClusterPt must be that point
theorem tendsto_atTop_unique_of_mapClusterPt {α : Type u_1} {β : Type u_2}
    [Nonempty α] [SemilatticeSup α] [TopologicalSpace β] [T2Space β]
    {f : α → β} {a b : β}
    (h : Filter.Tendsto f Filter.atTop (𝓝 a))
    (h' : MapClusterPt b Filter.atTop f) :
    a = b := by
  by_contra a_neq_b
  simp [tendsto_atTop_nhds] at h
  simp [mapClusterPt_iff_frequently, frequently_atTop, mem_nhds_iff] at h'
  obtain ⟨Ua, Ub, Ua_open, Ub_open, a_mem_Ua, b_mem_Ub, Ua_disjoint_Ub⟩ := t2_separation a_neq_b
  obtain ⟨N, N_def⟩ := h Ua a_mem_Ua Ua_open
  obtain ⟨n, n_large, f_n_mem_Ub⟩ := h' Ub Ub (by rfl) Ub_open b_mem_Ub N
  have f_n_mem_Ua := N_def n n_large
  let inter := Ua ∩ Ub
  simp [Disjoint] at Ua_disjoint_Ub
  have inter_empty := Ua_disjoint_Ub Set.inter_subset_left Set.inter_subset_right
  have f_n_mem_inter : f n ∈ Ua ∩ Ub := And.intro f_n_mem_Ua f_n_mem_Ub
  rewrite [inter_empty] at f_n_mem_inter
  contradiction



-- Proof of the generalized LaSalle's invariance theorem
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] --[TopologicalSpace U] [NonAssocSemiring U]

variable {K : Set U} {K_compact : IsCompact K} {F : U → U} {F_C1: ContDiffOn ℝ 1 F K}

def is_invariant (A : Set U) (y : ℝ → U) :=
    ∀ t : ℝ, 0 ≤ t → y t ∈ A

variable {K_invariant : ∀ y : ℝ → U, y 0 ∈ K → IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) → is_invariant K y}

noncomputable def sol := Classical.choose (IsPicardLindelof.exists_hasDerivAt_lipschitzWith K_compact F_C1 K_invariant)

def is_invariant_wrt_sols (A : Set U) :=
    ∀ y0 ∈ A, is_invariant A (sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0)

lemma K_invariant_wrt_sols :
    is_invariant_wrt_sols (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K := by
  intro y0 y0_def
  let y := sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0
  have sol_def := Classical.choose_spec (IsPicardLindelof.exists_hasDerivAt_lipschitzWith K_compact F_C1 K_invariant)
  obtain ⟨y_0_eq_y0, nε, nε_neg, y_integral_curve_on_Ioi, _⟩ := sol_def y0 y0_def
  have y_integral_curve_on_Ici : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) :=
    IsIntegralCurveOn.mono y_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nε_neg)
  have y_0_mem_K : y 0 ∈ K := by
    rewrite [←y_0_eq_y0] at y0_def
    exact y0_def
  exact K_invariant y y_0_mem_K y_integral_curve_on_Ici

def Γpos (y : ℝ → U) :=
    ⋂ ε > 0, ⋂ T > 0, {p : U | Set.Ioi T ∩ y ⁻¹' (Metric.ball p ε) ≠ ∅}

def cluster_at_infinity (y0 : U) : Set U :=
  {p : U | MapClusterPt p atTop (sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0)}

lemma plim_set_cluster {y0 : U} :
    Γpos (sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0)
      = cluster_at_infinity (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0 := by
  simp [Γpos, cluster_at_infinity]
  ext p
  simp [MapClusterPt, ClusterPt, inf_map_atTop_neBot_iff]
  apply Iff.intro
  · intro h Sp Sp_def T
    rewrite [Metric.mem_nhds_iff] at Sp_def
    obtain ⟨ε, ε_pos, ε_def⟩ := Sp_def
    have hε := h ε ε_pos
    have max_T_1_gt_0 : 0 < max T 1 := by
      calc 0 < (1 : ℝ) := by linarith
           _ ≤ (max T 1) := by apply le_max_right
    have hT := hε (max T 1) max_T_1_gt_0
    simp [←Set.nonempty_iff_ne_empty] at hT
    obtain ⟨t, t_large, t_def⟩ := hT
    use t
    apply And.intro
    · rewrite [Set.mem_Ioi] at t_large
      have max_T_1_ge_T : T ≤ max T 1 := by apply le_max_left
      linarith
    · exact Set.mem_of_mem_of_subset t_def ε_def
  · intro h ε ε_pos T T_pos
    obtain ⟨t, t_large, t_def⟩ := h (Metric.ball p ε) (Metric.ball_mem_nhds p ε_pos) (T + 1)
    simp [←Set.nonempty_iff_ne_empty]
    use t
    apply And.intro
    · rewrite [Set.mem_Ioi]
      linarith
    · exact t_def

def clusters_in (f : Filter U) (A : Set U) := ∃ p ∈ A, ClusterPt p f

def limS (A : Set U) : Set U :=
    ⋃ y0 ∈ A, cluster_at_infinity (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0

lemma clusterpts_subset_of_compact_invariant (A : Set U) {y0 : U} (y0_def : y0 ∈ A) :
    (A ⊆ K) → (IsCompact A) → (is_invariant_wrt_sols (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) A) →
    cluster_at_infinity (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0 ⊆ A := by
  intro A_subset_K A_compact A_invariant p p_def
  rewrite [cluster_at_infinity, Set.mem_setOf] at p_def
  apply IsClosed.mem_of_mapClusterPt (IsCompact.isClosed A_compact) p_def
  rewrite [Filter.eventually_atTop]
  use 0
  exact A_invariant y0 y0_def

lemma limS_subset_K : limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K ⊆ K := by
  intro p p_def
  rewrite [limS, Set.mem_iUnion₂] at p_def
  obtain ⟨y0, y0_def, y_def⟩ := p_def
  let y := sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0
  have sol_def := Classical.choose_spec (IsPicardLindelof.exists_hasDerivAt_lipschitzWith K_compact F_C1 K_invariant)
  obtain ⟨y_0_eq_y0, nε, nε_neg, y_integral_curve_on_Ioi, _⟩ := sol_def y0 y0_def
  have y_integral_curve_on_Ici : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) :=
    IsIntegralCurveOn.mono y_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nε_neg)
  rewrite [←y_0_eq_y0] at y0_def
  rewrite [cluster_at_infinity, Set.mem_setOf] at y_def
  apply IsClosed.mem_of_mapClusterPt (IsCompact.isClosed K_compact) y_def
  rewrite [Filter.eventually_atTop]
  use 0
  exact K_invariant (sol y0) y0_def y_integral_curve_on_Ici

lemma clusters_in_limS :
    ∀ y0 ∈ K, clusters_in (map (sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0) atTop) (limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K) := by
  intro y0 y0_def
  let y := sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0
  have clusters_in_K : clusters_in (map y atTop) K := by
    apply IsCompact.exists_clusterPt K_compact
    intro S S_def
    simp
    use 0
    intro t t_def
    have y_t_in_A : y t ∈ K := K_invariant_wrt_sols y0 y0_def t t_def
    exact Set.mem_of_mem_of_subset y_t_in_A S_def
  obtain ⟨p, p_def, p_clusterpt⟩ := clusters_in_K
  use p
  apply And.intro
  · simp [limS]
    use y0, y0_def
    rewrite [cluster_at_infinity]
    exact p_clusterpt
  · exact p_clusterpt

lemma clusters_to_limS : ∀ y0 ∈ K,
    cluster_at_infinity (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0
        ⊆ limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K := by
  intro y0 y0_def p p_def
  simp [limS]
  use y0

include F F_C1 K K_compact K_invariant in
lemma integral_curve_continues (y yt₀ : ℝ → U) {t₀ : ℝ}
    (y0_mem_K : y 0 ∈ K) (t₀_nonneg : 0 ≤ t₀)
    (yt₀_def : yt₀ 0 = y t₀)
    (hy : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0))
    (hyt₀ : IsIntegralCurveOn yt₀ (Function.const ℝ F) (Set.Ici 0)) :
    ∀ t : ℝ, 0 ≤ t → yt₀ t = y (t₀ + t) := by
  intro t t_def
  let yt₀' := fun (t : ℝ) => y (t₀ + t)
  have hyt₀' : IsIntegralCurveOn yt₀' (Function.const ℝ F) (Set.Ici 0) := by
    intro t t_def
    simp at t_def
    by_cases h : 0 = t ∧ 0 = t₀
    · simp [yt₀']
      rewrite [←h.left, ←h.right]
      ring_nf
      exact hy 0 (Set.mem_Ici.2 (by linarith))
    · have t₀t_pos : 0 < t₀ + t := by
        rewrite [not_and_or] at h
        obtain t_nonzero | t₀_nonzero := h
        · linarith [lt_of_le_of_ne t_def t_nonzero]
        · linarith [lt_of_le_of_ne t₀_nonneg t₀_nonzero]
      have shift : yt₀' t = y (t₀ + t) := rfl
      simp
      have t₀t_mem_ici_0 : t₀ + t ∈ Set.Ici 0 := by
        simp
        linarith
      apply HasDerivAt.hasDerivWithinAt
      apply HasDerivAt.comp_const_add
      apply (hy (t₀ + t) t₀t_mem_ici_0).hasDerivAt
      rewrite [mem_nhds_iff]
      use Set.Ioo 0 (t₀ + t + 1)
      apply And.intro (subset_trans Set.Ioo_subset_Ioi_self Set.Ioi_subset_Ici_self)
      apply And.intro isOpen_Ioo
      rewrite [Set.mem_Ioo]
      exact And.intro (by linarith) (by linarith)
  have yt₀_eq_yt₀'_on : Set.EqOn yt₀ yt₀' (Set.Icc 0 t) := by
    obtain ⟨L', L'_def⟩ := ContDiffOn.exists_lipschitzOnWith' F_C1 (by trivial) K_compact
    have hv : ∀ t' ∈ Set.Ico 0 t, LipschitzOnWith L' ((Function.const ℝ F) t') ((Function.const ℝ K) t') := by simp [L'_def]
    have hf : ContinuousOn yt₀ (Set.Icc 0 t) := by
      intro t' t'_def
      apply HasDerivWithinAt.continuousWithinAt
      have hyt₀_on_ici := IsIntegralCurveOn.mono hyt₀ (Set.Icc_subset_Ici_self (a := t))
      exact hyt₀_on_ici t' t'_def
    have hf' : ∀ t' ∈ Set.Ico 0 t, HasDerivWithinAt yt₀ ((Function.const ℝ F) t' (yt₀ t')) (Set.Ici t') t' := by
      intro t' t'_def
      have hyt₀_on_ici := IsIntegralCurveOn.mono hyt₀ (Set.Ici_subset_Ici (a := t') (b := (0 : ℝ)).2 (Set.mem_Ico.1 t'_def).left)
      exact hyt₀_on_ici t' (Set.mem_Ici.2 (by rfl))
    have hfs : ∀ t' ∈ Set.Ico 0 t, yt₀ t' ∈ (Function.const ℝ K) t' := by
      intro t' t'_def
      refine K_invariant yt₀ ?_ hyt₀ t' (Set.mem_Ico.1 t'_def).left
      rewrite [yt₀_def]
      exact K_invariant y y0_mem_K hy t₀ t₀_nonneg
    have hg : ContinuousOn yt₀' (Set.Icc 0 t) := by
      intro t' t'_def
      apply HasDerivWithinAt.continuousWithinAt
      have hyt₀'_on_ici := IsIntegralCurveOn.mono hyt₀' (Set.Icc_subset_Ici_self (a := t))
      exact hyt₀'_on_ici t' t'_def
    have hg' : ∀ t' ∈ Set.Ico 0 t, HasDerivWithinAt yt₀' ((Function.const ℝ F) t' (yt₀' t')) (Set.Ici t') t' := by
      intro t' t'_def
      have hyt₀'_on_ici := IsIntegralCurveOn.mono hyt₀' (Set.Ici_subset_Ici (a := t') (b := (0 : ℝ)).2 (Set.mem_Ico.1 t'_def).left)
      exact hyt₀'_on_ici t' (Set.mem_Ici.2 (by rfl))
    have hgs : ∀ t' ∈ Set.Ico 0 t, yt₀' t' ∈ (Function.const ℝ K) t' := by
      intro t' t'_def
      refine K_invariant yt₀' ?_ hyt₀' t' (Set.mem_Ico.1 t'_def).left
      simp [yt₀']
      exact K_invariant y y0_mem_K hy t₀ t₀_nonneg
    have ha : yt₀ 0 = yt₀' 0 := by simp [yt₀', yt₀_def]
    exact ODE_solution_unique_of_mem_Icc_right hv hf hf' hfs hg hg' hgs ha
  have t_mem_icc : t ∈ Set.Icc 0 t := by trivial
  exact yt₀_eq_yt₀'_on t_mem_icc

include K_compact K_invariant in
lemma invariant_pos_limit_set {y0 : U} (y0_def : y0 ∈ K) :
    is_invariant_wrt_sols (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant)
      (cluster_at_infinity (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0) := by
  /-
    We need to show that for each point zt on z, y is frequently close to zt.

    General strategy:
    Get a small ball about z0. We will find a point yτ in this ball and travel for a length of
    time t along both y and z to get to the ball about zt. Since (sol _ t) is Lipschitz wrt
    initial point with constant L', the distance between the curves is bounded by L' times the
    size of the ball about z0. Hence if the ball about z0 is small enough, we can guarantee
    yτt is in the ball about zt.
  -/

  intro z0 z0_def t t_nonneg
  let y := sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0
  let z := sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) z0

  -- Obtain a couple properties of sol
  have sol_def := Classical.choose_spec (IsPicardLindelof.exists_hasDerivAt_lipschitzWith K_compact F_C1 K_invariant)
  obtain ⟨y_0_eq_y0, nε, nε_neg, y_integral_curve_on_Ioi, _⟩ := sol_def y0 y0_def
  have y_integral_curve_on_Ici : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) :=
    IsIntegralCurveOn.mono y_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nε_neg)
  have y_0_mem_K : y 0 ∈ K := by
    rewrite [←y_0_eq_y0] at y0_def
    exact y0_def
  have z0_mem_K := Set.mem_of_mem_of_subset z0_def
      (clusterpts_subset_of_compact_invariant K y0_def (by rfl) K_compact K_invariant_wrt_sols)
  obtain ⟨_, _, _, _, L', L'_def⟩ := sol_def z0 z0_mem_K

  -- Get a ball about zt. We will need to show that y is frequently in this ball.
  rewrite [cluster_at_infinity, Set.mem_setOf, mapClusterPt_iff_frequently]
  intro Szt Szt_def
  obtain ⟨Nhd', Nhd'_def, Nhd'_open, zt_mem_Nhd'⟩ := mem_nhds_iff.1 Szt_def
  rewrite [Metric.isOpen_iff] at Nhd'_open
  obtain ⟨ε, ε_pos, ε_ball_subset⟩ := Nhd'_open (z t) zt_mem_Nhd'

  -- Get a small ball about z0
  let Sz0 := Metric.ball z0 (ε / (L' + 1))
  have Sz0_def : Sz0 ∈ 𝓝 z0 := by
    rewrite [mem_nhds_iff]
    use Sz0
    apply And.intro Set.Subset.rfl
    apply And.intro Metric.isOpen_ball
    apply Metric.mem_ball_self
    rewrite [div_pos_iff_of_pos_left ε_pos]
    calc (0 : ℝ)
      _ ≤ L' := NNReal.coe_nonneg L'
      _ < L' + 1 := by linarith
  rewrite [cluster_at_infinity, Set.mem_setOf, mapClusterPt_iff_frequently] at z0_def
  have Sz0_def := z0_def Sz0 Sz0_def

  -- Find τ such that yτ is in the ball about z0
  rewrite [frequently_atTop]
  intro T
  let T' := max T 0
  have T'_nonneg : 0 ≤ T' := le_max_right T 0
  obtain ⟨τ, τ_large, τ_def⟩ := frequently_atTop.1 Sz0_def T'
  have τ_nonneg : 0 ≤ τ := by linarith
  rewrite [Metric.mem_ball] at τ_def

  -- Travel along y and z
  use τ + t
  have τt_large : τ + t ≥ T := by
    calc τ + t
      _ ≥ T' + t := by rel [τ_large]
      _ ≥ T + t := by rel [le_max_left T 0]
      _ ≥ T := by linarith
  apply And.intro τt_large
  refine Set.mem_of_mem_of_subset ?_ Nhd'_def
  refine Set.mem_of_mem_of_subset ?_ ε_ball_subset
  let yτ := sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) (y τ)
  have y_continues : y (τ + t) = yτ t := by
    obtain ⟨yτ_0_eq_y_τ, nετ, nετ_neg, yτ_integral_curve_on_Ioi, _⟩ := sol_def (y τ) (K_invariant y y_0_mem_K y_integral_curve_on_Ici τ τ_nonneg)
    have yτ_integral_curve_on_Ici : IsIntegralCurveOn yτ (Function.const ℝ F) (Set.Ici 0) :=
      IsIntegralCurveOn.mono yτ_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nετ_neg)
    symm
    exact integral_curve_continues (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant)
      y yτ y_0_mem_K τ_nonneg yτ_0_eq_y_τ y_integral_curve_on_Ici yτ_integral_curve_on_Ici
      t t_nonneg
  simp [y, yτ] at y_continues
  rewrite [Metric.mem_ball, y_continues]

  -- Bound the distance between yτt and zt
  specialize L'_def t t_nonneg
  rewrite [lipschitzOnWith_iff_dist_le_mul] at L'_def
  have y_τ_mem_K : y τ ∈ K := by
    exact K_invariant y y_0_mem_K y_integral_curve_on_Ici τ τ_nonneg
  have y_τ_close := L'_def (y τ) y_τ_mem_K z0 z0_mem_K
  have L'_lt_add_one : 0 < L' + (1 : ℝ) := by
    calc (0 : ℝ)
      _ < 0 + 1 := by linarith
      _ ≤ ↑L' + (1 : ℝ) := by rel [NNReal.coe_nonneg L']
  have L'_ratio_lt_one : L' / (L' + (1 : ℝ)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  calc dist (yτ t) (z t)
    _ ≤ L' * dist (y τ) z0 := y_τ_close
    _ ≤ L' * (ε / (L' + 1)) := mul_le_mul_of_nonneg_left (le_of_lt τ_def) (NNReal.coe_nonneg L')
    _ = ε * (L' / (L' + 1)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left L'_ratio_lt_one ε_pos
    _ = ε := by ring

include K_compact K_invariant in
lemma invariant_limS :
    is_invariant_wrt_sols (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) (limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K) := by
  intro y0 y0_def t t_nonneg
  rewrite [limS, Set.mem_iUnion₂] at y0_def
  obtain ⟨y0', y0'_def, y0_clusterpt⟩ := y0_def
  have y_t_clusterpt : sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0 t ∈ cluster_at_infinity (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0' :=
    invariant_pos_limit_set y0'_def y0 y0_clusterpt t t_nonneg
  have clusterpts_subset_limS : cluster_at_infinity (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0' ⊆ limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K := by
    intro p p_def
    rewrite [cluster_at_infinity, Set.mem_setOf] at p_def
    rewrite [limS, Set.mem_iUnion₂]
    use y0', y0'_def
    exact p_def
  exact Set.mem_of_mem_of_subset y_t_clusterpt clusterpts_subset_limS

lemma stable_limS (V : U → ℝ) :
    (∀ p : U, p ∈ K → DifferentiableAt ℝ V p) →
    (∀ p : U, p ∈ K → ((fderiv ℝ V p) ∘ F) p ≤ 0) →
    limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K ⊆ {p ∈ K | ((fderiv ℝ V p) ∘ F) p = 0} := by
  let V' := fderiv ℝ V
  intro V_differentiable tildeV_nonpos p p_def
  simp
  apply And.intro (Set.mem_of_mem_of_subset p_def limS_subset_K)

  simp [limS] at p_def
  obtain ⟨y0, y0_mem_K, p_mem_cluster_y0⟩ := p_def
  have p_mem_K : p ∈ K := by
    apply Set.mem_of_mem_of_subset p_mem_cluster_y0
    exact subset_trans (clusters_to_limS y0 y0_mem_K) limS_subset_K

  -- Some properties of z will come from the fact that p is a cluster point of some solution y
  let y := sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0
  have sol_def := Classical.choose_spec (IsPicardLindelof.exists_hasDerivAt_lipschitzWith K_compact F_C1 K_invariant)
  obtain ⟨y_0_eq_y0, nε, nε_neg, y_integral_curve_on_Ioi_choose, _⟩ := sol_def y0 y0_mem_K
  have y_integral_curve_on_Ioi : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ioi nε) := y_integral_curve_on_Ioi_choose
  have y_integral_curve_on_Ici : IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) :=
    IsIntegralCurveOn.mono y_integral_curve_on_Ioi (Set.Ici_subset_Ioi.2 nε_neg)
  have y_0_mem_K : y 0 ∈ K := by
    rewrite [←y_0_eq_y0] at y0_mem_K
    exact y0_mem_K
  have y_differentiable : ∀ t > 0, DifferentiableAt ℝ y t := by
    intro t t_pos
    apply DifferentiableWithinAt.differentiableAt
    · apply HasDerivWithinAt.differentiableWithinAt
      apply IsIntegralCurveOn.mono y_integral_curve_on_Ici Set.Ioi_subset_Ici_self
      exact t_pos
    · exact Ioi_mem_nhds t_pos
  have y_deriv : ∀ t ∈ Set.Ici 0, deriv y t = F (y t) := by
    intro t t_nonneg
    simp at t_nonneg
    have t_mem_Ioi_nε : nε < t := by linarith
    have t_mem_closure_Ioi_nε : t ∈ closure (Set.Ioi nε) := by
      simp
      linarith
    rewrite [←derivWithin_of_isOpen (isOpen_Ioi (a := nε)) t_mem_Ioi_nε]
    have uniqueDiffWithinAt_t :=
      uniqueDiffWithinAt_convex_of_isRCLikeNormedField (𝕜 := ℝ) (x := t) (convex_Ioi nε) (by simp) t_mem_closure_Ioi_nε
    simp [(y_integral_curve_on_Ioi t t_mem_Ioi_nε).derivWithin uniqueDiffWithinAt_t]

  let Vy := V ∘ y

  -- Vy is differentiable on its tail
  have V_differentiable_at_y : ∀ t ≥ 0, DifferentiableAt ℝ V (y t) := by
    intro t t_nonneg
    exact V_differentiable (y t) (K_invariant y y_0_mem_K y_integral_curve_on_Ici t t_nonneg)
  have Vy_differentiable : ∀ t > 0, DifferentiableAt ℝ Vy t := by
    intro t t_pos
    have t_nonneg : 0 ≤ t := by linarith
    exact DifferentiableAt.comp t (V_differentiable_at_y t t_nonneg) (y_differentiable t t_pos)
  have Vy_deriv : ∀ t > 0, deriv Vy t = (V' (y t)) (F (y t)) := by
    intro t t_pos
    have t_nonneg : 0 ≤ t := by linarith
    have Vy_deriv := fderiv_comp_deriv t (V_differentiable_at_y t t_nonneg) (y_differentiable t t_pos)
    simp [Vy, V', Vy_deriv, y_deriv t t_nonneg]

  -- The tail of Vy is antitone, meaning it clusters
  have Vy_antitoneOn : AntitoneOn Vy (Set.Ici 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
    · intro t t_ge_1
      simp at t_ge_1
      have t_pos : 0 < t := by linarith
      exact (Vy_differentiable t t_pos).continuousAt.continuousWithinAt
    · intro t t_gt_1
      simp at t_gt_1
      have t_pos : 0 < t := by linarith
      refine HasDerivWithinAt.mono ?_ interior_subset
      exact (Vy_differentiable t t_pos).hasDerivAt.hasDerivWithinAt
    · intro t t_gt_1
      simp at t_gt_1
      have t_pos : 0 < t := by linarith
      simp [Vy_deriv t t_pos]
      exact tildeV_nonpos (y t) (K_invariant y y_0_mem_K y_integral_curve_on_Ici t (by linarith))
  have V_p_clusterpt_Vy : MapClusterPt (V p) atTop Vy :=
    MapClusterPt.continuousAt_comp (V_differentiable p p_mem_K).continuousAt p_mem_cluster_y0

  -- This cluster point must actually be a limit point
  have Vy_converges_to_V_p : Tendsto Vy atTop (𝓝 (V p)) := by
    have Vy_econverges : Tendsto Vy atTop atBot ∨ ∃ l : ℝ, Tendsto Vy atTop (𝓝 l) :=
      tendsto_atTop_of_antitoneOn_Ici Vy_antitoneOn
    obtain Vy_diverges_to_neg_inf | Vy_converges := Vy_econverges
    · simp [tendsto_atTop_atBot] at Vy_diverges_to_neg_inf
      simp [MapClusterPt, clusterPt_iff_frequently] at V_p_clusterpt_Vy
      obtain ⟨N, N_def⟩ := Vy_diverges_to_neg_inf ((V p) - 1)
      let B := Metric.ball (V p) 1
      have B_mem_nhds_V_p : B ∈ 𝓝 (V p) := by simp [B, Metric.ball_mem_nhds]
      specialize V_p_clusterpt_Vy B B_mem_nhds_V_p
      simp [frequently_atTop] at V_p_clusterpt_Vy
      obtain ⟨n, n_large, n_def⟩ := V_p_clusterpt_Vy N
      simp [B, Metric.mem_ball, dist] at n_def
      specialize N_def n n_large
      have h_contra : (1 : ℝ) < 1 := by
        calc 1
          _ = V p - (V p - 1) := by ring
          _ ≤ V p - Vy n := by linarith
          _ ≤ |V p - Vy n| := by apply le_abs_self
          _ = |Vy n - V p| := by apply abs_sub_comm
          _ < 1 := by apply n_def
      linarith
    · obtain ⟨l, Vy_converges_to_l⟩ := Vy_converges
      have l_eq_V_p : l = V p := tendsto_atTop_unique_of_mapClusterPt Vy_converges_to_l V_p_clusterpt_Vy
      rewrite [←l_eq_V_p]
      exact Vy_converges_to_l

  -- V is constantly V p on the set of cluster points of p
  let preim := V ⁻¹' {V p}
  have V_cluster_eq_V_p : cluster_at_infinity (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0 ⊆ preim := by
    intro p' p'_def
    simp [preim]
    have V_p'_mapClusterPt : MapClusterPt (V p') atTop Vy := by
      apply MapClusterPt.continuousAt_comp
      have p'_mem_K : p' ∈ K := Set.mem_of_mem_of_subset p'_def
          (clusterpts_subset_of_compact_invariant K y0_mem_K (by rfl) K_compact K_invariant_wrt_sols)
      apply (V_differentiable p' p'_mem_K).continuousAt
      exact p'_def
    symm
    exact tendsto_atTop_unique_of_mapClusterPt Vy_converges_to_V_p V_p'_mapClusterPt

  let z := sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) p
  obtain ⟨z_0_eq_p_choose, nε, nε_neg, z_integral_curve_on_Ioi_choose, _⟩ := sol_def p p_mem_K
  have z_integral_curve_on_Ioi : IsIntegralCurveOn z (Function.const ℝ F) (Set.Ioi nε) := z_integral_curve_on_Ioi_choose
  have z_0_eq_p : z 0 = p := z_0_eq_p_choose
  have z_0_mem_K : z 0 ∈ K := by
    rewrite [←z_0_eq_p] at p_mem_K
    exact p_mem_K

  -- z is differentiable and has derivative F p
  have z_differentiable_at_0 : DifferentiableAt ℝ z 0 := by
    apply DifferentiableWithinAt.differentiableAt
    · exact (z_integral_curve_on_Ioi 0 (Set.mem_Ioi.2 nε_neg)).differentiableWithinAt
    · simp [mem_nhds_iff]
      use (Set.Ioi nε)
      simp [isOpen_Ioi, nε_neg]
  have z_deriv : deriv z 0 = F p := by
    rewrite [←derivWithin_of_isOpen (f := z) (x := (0 : ℝ)) (isOpen_Ioi (a := nε)) (by simp [nε_neg])]
    have uniqueDiffWithinAt_0 :=
      uniqueDiffWithinAt_convex_of_isRCLikeNormedField (𝕜 := ℝ) (x := 0) (convex_Ioi nε) (by simp) (by simp [le_of_lt, nε_neg])
    rewrite [(z_integral_curve_on_Ioi 0 (by simp [nε_neg])).derivWithin uniqueDiffWithinAt_0]
    simp [z_0_eq_p]

  let Vz := V ∘ z

  -- The derivative of Vz at 0 is exactly (V' p) (F p)
  have V_differentiable_at_z_0 := V_differentiable (z 0) z_0_mem_K
  have Vz_differentiable_at_0 : DifferentiableAt ℝ Vz 0 := by
    exact DifferentiableAt.comp 0 V_differentiable_at_z_0 z_differentiable_at_0
  have Vz_deriv : deriv Vz 0 = (V' p) (F p) := by
    have Vz_deriv := fderiv_comp (0 : ℝ) V_differentiable_at_z_0 z_differentiable_at_0
    rewrite [←fderiv_apply_one_eq_deriv]
    simp [Vz, V', Vz_deriv, z_0_eq_p, z_deriv]

  -- Vz is constant, therefore the derivative of Vz (at 0) is 0
  have Vz_const : ∀ t ∈ Set.Ici (0 : ℝ), Vz t = V p := by
    intro t t_nonneg
    have z_t_mem_cluster := invariant_pos_limit_set (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0_mem_K p p_mem_cluster_y0 t t_nonneg
    have z_t_mem_preim : z t ∈ preim := by
      simp [z]
      exact Set.mem_of_mem_of_subset z_t_mem_cluster V_cluster_eq_V_p
    exact z_t_mem_preim
  have Vz_deriv_eq_0 : deriv Vz 0 = 0 := by
    have Vz_hasDerivAt := hasDerivAt_deriv_iff.2 Vz_differentiable_at_0
    simp [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff, eventually_nhds_iff] at Vz_hasDerivAt
    by_contra deriv_nonzero
    have c_pos : |deriv Vz 0| / 2 > 0 := by
      have abs_deriv_pos := abs_pos.2 deriv_nonzero
      linarith
    specialize Vz_hasDerivAt c_pos
    obtain ⟨S, S_def, S_open, zero_mem_S⟩ := Vz_hasDerivAt
    obtain ⟨ε, ε_pos, ε_def⟩ := Metric.isOpen_iff.1 S_open 0 zero_mem_S
    let δ := ε / 2
    have δ_pos : 0 < δ := by simp [δ, ε_pos]
    have δ_mem_Ici_0 : δ ∈ Set.Ici 0 := by simp [le_of_lt δ_pos]
    have δ_mem_S : δ ∈ S := by
      refine Set.mem_of_mem_of_subset ?_ ε_def
      simp [abs_of_pos δ_pos]
      simp [δ]
      exact ε_pos
    specialize S_def δ δ_mem_S
    simp [Vz_const δ δ_mem_Ici_0, Vz_const 0 Set.self_mem_Ici] at S_def
    rewrite [mul_comm] at S_def
    have h_contra := le_of_mul_le_mul_right S_def (abs_pos_of_pos δ_pos)
    linarith
  rewrite [←Vz_deriv_eq_0, Vz_deriv]
  simp [V']

theorem generalized_lasalle_invariance {F : U → U} {K : Set U}
    (K_compact : IsCompact K) (F_C1: ContDiffOn ℝ 1 F K)
    (K_invariant : ∀ y : ℝ → U, y 0 ∈ K → IsIntegralCurveOn y (Function.const ℝ F) (Set.Ici 0) → is_invariant K y)
    (V : U → ℝ)
    (V_diff : ∀ p : U, p ∈ K → DifferentiableAt ℝ V p)
    -- tildeV p = ((V' p) ∘ F) p
    (tildeV_leq_0 : ∀ p ∈ K, ((fderiv ℝ V p) ∘ F) p ≤ 0) :
    -- L ⊆ E
    (limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K ⊆ {p ∈ K | ((fderiv ℝ V p) ∘ F) p = 0})
    -- L is invariant
    ∧ (is_invariant_wrt_sols (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) (limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K))
    -- y has cluster points in L
    ∧ (∀ y0 ∈ K, clusters_in (map (sol (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0) atTop) (limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K))
    -- all cluster points of y are in L
    ∧ (∀ y0 ∈ K, cluster_at_infinity (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) y0 ⊆ limS (K_compact := K_compact) (F_C1 := F_C1) (K_invariant := K_invariant) K) := by
  apply And.intro
  · exact stable_limS V V_diff tildeV_leq_0
  apply And.intro
  · exact invariant_limS
  apply And.intro
  · exact clusters_in_limS
  · exact clusters_to_limS
