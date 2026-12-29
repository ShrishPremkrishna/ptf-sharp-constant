import Sharp.Lower.TestsEvents
import Sharp.Lower.TestsReflect
import Sharp.Lower.TestsMeas
import Sharp.Lower.TestsScoreLine
import Sharp.Transfer.Spec

/-! The four tests of §7.3 satisfy the hypotheses of the comparison step. -/
namespace Sharp
open TestsSpec

example : NormEvents := testNorm_events
example : RatioEvents := testRatio_events
example : PlanarEvents := testPlanar_events
example : ScoreEvents := testScore_events
example : NormLine := testNorm_line
example : RatioLine := testRatio_line
example : PlanarLine := testPlanar_line
example : ScoreLine := testScore_line
example : TestReflect := test_reflect
example : TestBound := test_bound
example : TestMeasurable := test_measurable

theorem testNorm_admissible (d : ℕ) {a : ℝ} (ha : 0 < a) :
    AdmissibleTest d (fun P => testNorm a P) where
  line := testNorm_line d a ha
  bdd := ⟨1, fun P => (test_bound P a 0 0 0 0 0 0).1⟩
  symm P s hs := (test_reflect P s hs a 0 0 0 0 0 0).1
  meas S c Q hc := (test_measurable a 0 0 0 0 0 0).1 S c Q hc

theorem testRatio_admissible (d : ℕ) {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    AdmissibleTest d (fun P => testRatio a k P) where
  line := testRatio_line d a k ha hk
  bdd := ⟨1, fun P => (test_bound P a k 0 0 0 0 0).2.1⟩
  symm P s hs := (test_reflect P s hs a k 0 0 0 0 0).2.1
  meas S c Q hc := (test_measurable a k 0 0 0 0 0).2.1 S c Q hc

theorem testPlanar_admissible (d : ℕ) {a K δ : ℝ} (ha : 0 < a) (hK : 0 < K) (hδ : 0 < δ) :
    AdmissibleTest d (fun P => testPlanar a K δ P) where
  line := testPlanar_line d a K δ ha hK hδ
  bdd := ⟨1, fun P => (test_bound P a 0 K δ 0 0 0).2.2.1⟩
  symm P s hs := (test_reflect P s hs a 0 K δ 0 0 0).2.2.1
  meas S c Q hc := (test_measurable a 0 K δ 0 0 0).2.2.1 S c Q hc

theorem testScore_admissible (d : ℕ) {a θ ℓ : ℝ} (β : ℝ) (ha : 0 < a) (hθ : 0 < θ) (hℓ : 0 < ℓ) :
    AdmissibleTest d (fun P => testScore a β θ ℓ P) where
  line := testScore_line d a β θ ℓ ha hθ hℓ
  bdd := ⟨1 / (θ * cstar), fun P => (test_bound P a 0 0 0 β θ ℓ).2.2.2 hθ hℓ⟩
  symm P s hs := (test_reflect P s hs a 0 0 0 β θ ℓ).2.2.2
  meas S c Q hc := (test_measurable a 0 0 0 β θ ℓ).2.2.2 S c Q hc

#print axioms testNorm_events
#print axioms testRatio_events
#print axioms testPlanar_events
#print axioms testScore_events
#print axioms test_reflect
#print axioms test_bound
#print axioms testNorm_admissible
#print axioms testRatio_admissible
#print axioms testPlanar_admissible
#print axioms testScore_admissible
end Sharp
