module

public import Birrell.NineNumFirst

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
noncomputable section

set_option maxHeartbeats 1400000

theorem score50_window :
    ScoreWindow 0.00005 0.00502 0.15540 0.451 := by
  apply check_score 1.144553822424010 1.316428454973097 1.125528815211603 0.014177766590999
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [mixP,highL,lowL,T0,L0,p0,step]

theorem score50 : ScoreCert 0.00005 0.00502 0.15540 :=
  score50_window.cert

theorem pair50_window :
    PairWindow 0.00005 0.00754 0.10124571 1.645 0.191 := by
  apply check_pair 1.137261533029218 1.285207222116889 1.161051625364645 0.014195754883187
    0.109959844498856 1.731992632935630 10124571
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [FloorChecks,RootBox,C,L0,step]
  · norm_num [mixP,p0,step]
  · norm_num [highL,lowL,L0,step]

theorem pair50 : PairCert 0.00005 0.00754 0.10124571 :=
  pair50_window.cert

theorem score100_window :
    ScoreWindow 0.0001 0.00418 0.158 0.753 := by
  apply check_score 1.145035146341979 1.317864722893972 1.123757488577182 0.020041931501142
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [mixP,highL,lowL,T0,L0,p0,step]

theorem score100 : ScoreCert 0.0001 0.00418 0.158 :=
  score100_window.cert

theorem pair100_window :
    PairWindow 0.0001 0.00650 0.1059757 1.715 0.698 := by
  apply check_pair 1.138164932936544 1.287921157402483 1.157953572171388 0.020065318601225
    0.109902276214193 1.731934578149368 10597570
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [FloorChecks,RootBox,C,L0,step]
  · norm_num [mixP,p0,step]
  · norm_num [highL,lowL,L0,step]

theorem pair100 : PairCert 0.0001 0.00650 0.1059757 :=
  pair100_window.cert

theorem score200_window :
    ScoreWindow 0.0002 0.00289 0.16140 1.840 := by
  apply check_score 1.145780636399474 1.319709852024414 1.121411426626575 0.028325230820701
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [mixP,highL,lowL,T0,L0,p0,step]

theorem score200 : ScoreCert 0.0002 0.00289 0.16140 :=
  score200_window.cert

theorem pair200_window :
    PairWindow 0.0002 0.00493 0.11265058 0.729 0.776 := by
  apply check_pair 1.139520754635954 1.291715372963532 1.153545591517486 0.028354250832167
    0.109815541267171 1.731818707734659 11265058
  · norm_num [InputChecks,lhs,B,A,C,RootBox,step]
  · norm_num [FloorChecks,RootBox,C,L0,step]
  · norm_num [mixP,p0,step]
  · norm_num [highL,lowL,L0,step]

theorem pair200 : PairCert 0.0002 0.00493 0.11265058 :=
  pair200_window.cert

end
end Birrell.Nine
