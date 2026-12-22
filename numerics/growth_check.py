import math
h=math.pi*(5**.5-1)/2; C=lambda s:math.cos(s*h); S=lambda s:math.sin(s*h); T=math.tan(h)**2
for q3,obs in((3,(41.11294-30.90471)/30),(10,(133.51172-99.50105)/30)):
    e=sum(-3*q3*C(1)**2*b*C(s)**2/(T*C(s)**2-S(s)**2) for s,b in((2,1),(0,2),(2,1)))/(4*C(1)**2)
    print(q3,'e=',e,'predicted slope',2*abs(e)/math.pi/math.e,'observed',obs)
