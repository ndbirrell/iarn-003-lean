module

public import Birrell.NineNumChecks

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
noncomputable section

set_option maxHeartbeats 1400000

theorem score25_window :
    ScoreWindow 0.000025 0.00558 0.15361 0.986 := by
  apply check_score 1.144253466398902 1.315430346250522 1.126739740593238 0.010028017307105
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [mixP,highL,lowL,T0,L0,p0,step]

theorem score25 : ScoreCert 0.000025 0.00558 0.15361 :=
  score25_window.cert

theorem pair25_window :
    PairWindow 0.000025 0.00824 0.0978962 1.236 0.720 := by
  apply check_pair 1.136650949134756 1.283272749301009 1.163232659468971 0.010041456377063
    0.109998643358431 1.732021699966206 9789620
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [FloorChecks,RootBox,C,L0,step]
  · norm_num [mixP,p0,step]
  · norm_num [highL,lowL,L0,step]

theorem pair25 : PairCert 0.000025 0.00824 0.0978962 :=
  pair25_window.cert

end
end Birrell.Nine
