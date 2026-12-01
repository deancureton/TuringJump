module

public import TuringJump.Coding.Priority.Runtime
public import TuringJump.Coding.Recovery.NoSplit

/-! Semantic recovery from the completed branches of the actual partial-base
priority runtime. Validity of the base index is used only at this bridge. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

open Forcing

theorem partialColumnOracle_eq_partialJoinOracle {B Y : Set ℕ} {d : ℕ}
    (hd : ∀ n, RelativeCode.evalNat (oracle B) d n = oracle Y n) (σ : List Bool) :
    partialColumnOracle B d σ = partialJoinOracle Y σ := by
  funext n
  cases h : n.bodd <;> simp [partialColumnOracle, partialJoinOracle, h, hd, oracle]

theorem eval_partialColumnOracle_sound {B Y G : Set ℕ} {d e n u : ℕ}
    (hd : ∀ n, RelativeCode.evalNat (oracle B) d n = oracle Y n)
    {σ : List Bool} (hσ : InitialSegment σ (setReal G))
    (hu : u ∈ RelativeCode.evalNat (partialColumnOracle B d σ) e n) :
    u ∈ RelativeCode.evalNat (oracle (setJoin Y G)) e n := by
  rw [partialColumnOracle_eq_partialJoinOracle hd] at hu
  exact eval_partialJoinOracle_sound Y G hσ (RelativeCode.ofNat e) hu

private theorem wordExtends_of_prefix {σ τ : List Bool} (h : σ <+: τ) :
    wordExtends τ σ := by
  refine ⟨h.length_le, fun i hi => ?_⟩
  simp only [wordBits, List.getD_eq_getElem _ false hi,
    List.getD_eq_getElem _ false (lt_of_lt_of_le hi h.length_le)]
  exact (h.getElem hi).symm

theorem hasCompletion_of_eval {B Y G : Set ℕ} {d e n u : ℕ}
    (hd : ∀ k, RelativeCode.evalNat (oracle B) d k = oracle Y k)
    {σ : List Bool} (hσ : InitialSegment σ (setReal G))
    (hu : u ∈ RelativeCode.evalNat (oracle (setJoin Y G)) e n) :
    HasCompletion B ((d,e),(σ,n)) := by
  obtain ⟨k,hk,hr⟩ := Inversion.eval_finite_prefix_beyond Y G (RelativeCode.ofNat e) hu σ.length
  refine ⟨realPrefix (setReal G) k,u,wordExtends_of_prefix (hσ.prefix_realPrefix hk),?_⟩
  rwa [partialColumnOracle_eq_partialJoinOracle hd]

theorem noCompletion_not_dom {B Y G : Set ℕ} {d e n : ℕ}
    (hd : ∀ k, RelativeCode.evalNat (oracle B) d k = oracle Y k)
    {σ : List Bool} (hσ : InitialSegment σ (setReal G))
    (hn : ¬ HasCompletion B ((d,e),(σ,n))) :
    ¬ (RelativeCode.evalNat (oracle (setJoin Y G)) e n).Dom := by
  intro hdom
  obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp hdom
  exact hn (hasCompletion_of_eval hd hσ hu)

theorem partialNoSplit_noSplit {B Y : Set ℕ} {d e : ℕ}
    (hd : ∀ n, RelativeCode.evalNat (oracle B) d n = oracle Y n)
    {σ : List Bool} (hno : PartialNoSplit B d e σ) :
    NoSplit Y (RelativeCode.ofNat e) σ := by
  intro τ ρ hτ hρ n u v hu hv
  apply hno n τ ρ u v (wordExtends_of_prefix hτ) (wordExtends_of_prefix hρ)
  · rwa [partialColumnOracle_eq_partialJoinOracle hd]
  · rwa [partialColumnOracle_eq_partialJoinOracle hd]

/-- Completed runtime outcomes recover the common set on any two paths through
its actual output words. The pending status 3 is deliberately excluded. -/
theorem priorityRuntime_recover {B Y Z G₀ G₁ : Set ℕ} {A : ℕ → Set ℕ}
    (p : PairedTestParameters) (hp : p.2.1.Valid)
    (hd : ∀ n, RelativeCode.evalNat (oracle B) p.1 n = oracle Y n)
    (hstatus : (priorityRuntime B A p).1 = 0 ∨
      (priorityRuntime B A p).1 = 1 ∨ (priorityRuntime B A p).1 = 2)
    (hleft : InitialSegment (priorityRuntime B A p).2.1.1 (setReal G₀))
    (hright : InitialSegment (priorityRuntime B A p).2.1.2.1 (setReal G₁))
    (hc₀ : RelativeCode.evalNat (oracle (setJoin Y G₀)) p.2.2.1 = oracle Z)
    (hc₁ : RelativeCode.evalNat (oracle (setJoin Y G₁)) p.2.2.2 = oracle Z) :
    SetReducible Z Y := by
  have hs := priorityRuntime_spec B A p hp
  rcases hstatus with hzero | hone | htwo
  · have he := priorityRuntime_unchanged_of_status_zero_or_three B A p (Or.inl hzero)
    rw [he] at hleft
    exact setReducible_of_noSplit Z Y G₀ (RelativeCode.ofNat p.2.2.1) hc₀
      p.2.1.1 hleft (partialNoSplit_noSplit hd (hs.2.1 hzero))
  · obtain ⟨u,v,hu,hv,hne⟩ := hs.2.2.1 hone
    have hu' := eval_partialColumnOracle_sound hd hleft hu
    have hv' := eval_partialColumnOracle_sound hd hright hv
    rw [hc₀] at hu'
    rw [hc₁] at hv'
    exact (hne (Part.mem_unique hu' hv')).elim
  · rcases hs.2.2.2.1 htwo with hdiv | hdiv
    · have hh := noCompletion_not_dom hd hleft hdiv
      rw [hc₀] at hh
      exact (hh (oracle_dom Z _)).elim
    · have hh := noCompletion_not_dom hd hright hdiv
      rw [hc₁] at hh
      exact (hh (oracle_dom Z _)).elim

end TuringJump.Coding
