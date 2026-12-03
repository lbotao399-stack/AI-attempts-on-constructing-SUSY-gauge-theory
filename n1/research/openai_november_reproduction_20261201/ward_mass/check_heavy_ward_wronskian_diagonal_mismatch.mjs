// Exact check on complete two-arc folded transfer fixtures.
import assert from 'node:assert/strict';
const t=12n;
let checked=0;
for(let seed=0n;seed<4096n;seed++){
  let U=0n,V=0n,G=0n,A=0n,t1=0n,t2=0n,a=0n,b=0n,e=0n,m=0n;
  for(let j=0n;j<6n;j++){
    const s=j%2n===0n?1n:-1n;
    const ell=1n+(seed*(j+1n)+j*j)%4n;
    const p=2n**ell, minor=2n**((4n-ell)*(t+1n)), major=minor*p**t;
    const sum=major+minor, diff=major-minor;
    // Use 32 times the centered sinh multiplier, integer at each gap.
    const l=16n*p-16n/p;
    const E=(seed*(7n+3n*j)+9n*j)%19n-9n;
    const B=(seed*(5n+2n*j)+4n*j)%17n-8n;
    const chi=E+B;
    U+=sum*chi**2n; V+=s*diff*chi**2n;
    G+=l*diff*chi**2n; A-=s*l*sum*chi**2n;
    t1-=l*diff*E*chi; t2-=s*l*sum*E*chi;
    a+=s*l*sum*E**2n; b+=s*l*sum*B**2n;
    e+=l*diff*E**2n; m+=l*diff*B**2n;
  }
  if(U===0n) continue;
  const P=t1*A+t2*G, delta=V*t2-U*t1;
  const W=U*G+V*A, d=b-a, T=U*(e-m)+V*d;
  assert.equal(2n*delta,W+T);
  assert.equal(2n*U*P,d*W-A*T);
  assert(W>=0n);
  checked++;
}
console.log(checked+' exact complete folded Ward checks');
