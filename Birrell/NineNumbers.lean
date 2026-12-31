module

public import Birrell.NineNumMiddle

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
noncomputable section

set_option maxHeartbeats 1400000

theorem score300_window :
    ScoreWindow 0.0003 0.00181 0.16405 1.068 := by
  apply check_score 1.146433197226878 1.321126528213488 1.119563540185248 0.034672408893075
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [mixP,highL,lowL,T0,L0,p0,step]

theorem score300 : ScoreCert 0.0003 0.00181 0.16405 :=
  score300_window.cert

theorem pair300_window :
    PairWindow 0.0003 0.00366 0.11776132 1.798 0.209 := by
  apply check_pair 1.140621869865361 1.294592159557321 1.150142048739607 0.034704583757330
    0.109745529921249 1.731703089985760 11776132
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [FloorChecks,RootBox,C,L0,step]
  · norm_num [mixP,p0,step]
  · norm_num [highL,lowL,L0,step]

theorem pair300 : PairCert 0.0003 0.00366 0.11776132 :=
  pair300_window.cert

theorem score400_window :
    ScoreWindow 0.0004 0.00085 0.16625 1.655 := by
  apply check_score 1.147030015795616 1.322286355626244 1.118014951853365 0.040017010845182
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [mixP,highL,lowL,T0,L0,p0,step]

theorem score400 : ScoreCert 0.0004 0.00085 0.16625 :=
  score400_window.cert

theorem pair400_window :
    PairWindow 0.0004 0.00253 0.12206121 0.432 0.523 := by
  apply check_pair 1.141589952087371 1.296993403691698 1.147259365842269 0.040050696216377
    0.109683348807484 1.731587693919249 12206121
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [FloorChecks,RootBox,C,L0,step]
  · norm_num [mixP,p0,step]
  · norm_num [highL,lowL,L0,step]

theorem pair400 : PairCert 0.0004 0.00253 0.12206121 :=
  pair400_window.cert

theorem score500_window :
    ScoreWindow 0.0005 0 0.16817 10.218 := by
  apply check_score 1.147591701123313 1.323286374901517 1.116652663096273 0.044721359549995
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [mixP,highL,lowL,T0,L0,p0,step]

theorem score500 : ScoreCert 0.0005 0 0.16817 :=
  score500_window.cert

theorem pair500_window :
    PairWindow 0.0005 0.00151 0.125844 1.852 0.227 := by
  apply check_pair 1.142472541098133 1.299091395323916 1.144708924586622 0.044755162463075
    0.109627311389899 1.731472487633835 12584400
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [FloorChecks,RootBox,C,L0,step]
  · norm_num [mixP,p0,step]
  · norm_num [highL,lowL,L0,step]

theorem pair500 : PairCert 0.0005 0.00151 0.125844 :=
  pair500_window.cert

theorem score660_window :
    ScoreWindow 0.00066 0 0.17087 295.014 := by
  apply check_score 1.148445451273619 1.324673337694995 1.114719941689391 0.051380930314660
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [mixP,highL,lowL,T0,L0,p0,step]

theorem score660 : ScoreCert 0.00066 0 0.17087 :=
  score660_window.cert

theorem pair660_window :
    PairWindow 0.00066 0 0.13116868 0.816 0.137 := by
  apply check_pair 1.143763262791768 1.302021458095986 1.141096018158682 0.051380930314660
    0.109544511501033 1.731288537477216 13116868
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [FloorChecks,RootBox,C,L0,step]
  · norm_num [mixP,p0,step]
  · norm_num [highL,lowL,L0,step]

theorem pair660 : PairCert 0.00066 0 0.13116868 :=
  pair660_window.cert

/-- Difference between the target loss and the attainable pre-dilution
loss, using the exact downward-rounded latitude. -/
def pairMargin (m θ : ℝ) := L0 - mixL m θ (pairLatitude m θ)

theorem PairWindow.margin {m θ z Δ δ : ℝ} (h : PairWindow m θ z Δ δ) :
    Rounded (pairMargin m θ * 1000000000) δ := by
  obtain ⟨a,_,_,_,g⟩ := h
  unfold pairMargin
  rwa [← a]

def lossMargins : Set ℝ :=
  {q | q = pairMargin 0.000025 0.00824 ∨ q = pairMargin 0.00005 0.00754 ∨
       q = pairMargin 0.0001 0.00650 ∨ q = pairMargin 0.0002 0.00493 ∨
       q = pairMargin 0.0003 0.00366 ∨ q = pairMargin 0.0004 0.00253 ∨
       q = pairMargin 0.0005 0.00151 ∨ q = pairMargin 0.00066 0}

theorem smallest_loss_margin :
    IsLeast lossMargins (pairMargin 0.00066 0) ∧
    0.0000000001365 < pairMargin 0.00066 0 ∧ pairMargin 0.00066 0 < 0.0000000001375 := by
  obtain ⟨_,a,b⟩ := pair660_window.margin
  refine ⟨⟨by simp [lossMargins],?_⟩,by linarith only [a],by linarith only [b]⟩
  rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · linarith only [b,pair25_window.margin.2.1]
  · linarith only [b,pair50_window.margin.2.1]
  · linarith only [b,pair100_window.margin.2.1]
  · linarith only [b,pair200_window.margin.2.1]
  · linarith only [b,pair300_window.margin.2.1]
  · linarith only [b,pair400_window.margin.2.1]
  · linarith only [b,pair500_window.margin.2.1]
  · exact le_rfl

end
end Birrell.Nine
