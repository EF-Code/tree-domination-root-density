"""Numerical witnesses only; analytic density proof uses Rouché."""
import mpmath as mp
mp.mp.dps=120
targets=[('1','0'),('-3','0'),('1','2'),('-1','1.5'),('-1','0.3'),('-0.4','0.2'),('-0.8','-0.1'),('-0.2','0'),('-1.6','0'),('-2.2','0.3')]
checks=0
for re,im in targets:
 z0=mp.mpc(re,im);outer=abs(1+z0)>1;sigma=-1 if outer else 1
 beta0=z0/(1+z0);b=mp.log(-beta0)
 if abs(b)<mp.mpf('1e-100'):b+=2*mp.j*mp.pi
 def a(z,m):
  S=(1+z)**m
  return z*z/((1+z)*(S+z)) if outer else z*z*S/((1+z)**2*S+z*(1+2*z))
 for m in [32,64,128,256]:
  a0=a(z0,m);M=int(mp.floor(1/abs(a0)));cm=M*a0
  wstar=sigma*(1+z0)*mp.log(b/cm)
  def func(w):
   z=z0+w/m
   return 1+z/(1+z)*mp.exp(M*mp.log1p(-a(z,m)))
  try:w=mp.findroot(func,(wstar,wstar+mp.mpf('0.01')),tol=mp.mpf('1e-75'),maxsteps=80)
  except ValueError:
   print('diagnostic did not converge',mp.nstr(z0),m,flush=True);continue
  res=abs(func(w))
  assert res<mp.mpf('1e-60')
  checks+=1
  print('target',mp.nstr(z0),'type', 'U' if outer else 'X','m',m,'scaled_error',mp.nstr(abs(w-wstar),8),'distance',mp.nstr(abs(w/m),8),'residual',mp.nstr(res,4),flush=True)
print('PASS',checks,'high precision complex root diagnostics; numerical only')
