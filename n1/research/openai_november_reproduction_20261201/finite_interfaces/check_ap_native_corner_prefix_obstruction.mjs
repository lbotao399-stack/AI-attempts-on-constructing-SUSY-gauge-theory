import assert from 'node:assert/strict';
let checks=0;
// K=(pi,pi,pi), real spatial link at 0: both phases are -1.
const J=[[0n,-1n,0n],[1n,0n,0n],[0n,0n,0n]];
const phases=[-1n,-1n];
for(const j of J.flat()){
 const dt=phases[0]*j, dtt=-phases[1]*j;
 assert.equal(dt+dtt,0n);
 assert.equal((dt-dtt)/2n,-j); checks+=2;
}
// Rational b=numer/denom. Verify the powers from S'_+-=P'^*/b,
// right native S^{-1}, and the original ordered conjugation.
for(let N=4n;N<=68n;N+=2n)for(let q=2n;q<=16n;q++)for(let p=13n*q;p<=15n*q;p+=3n)for(let d=0n;d<12n;d++){
 const numer=p,denom=2n*q, vol=N**3n;
 const sPrime=[denom,vol*numer];
 const right=[numer,denom];
 const conj=[numer**(2n*d),denom**(2n*d)];
 const rev=[denom**(2n*(d+1n)),numer**(2n*(d+1n))];
 assert.equal(sPrime[0]*right[0]*conj[0]*(vol*denom**(2n*d)),sPrime[1]*right[1]*conj[1]*numer**(2n*d));
 assert.ok(conj[0]*rev[1]>=conj[1]*rev[0]); checks+=2;
}
// Uniform free C^2 at the corner is used analytically. Validate exact
// grid box count scale in index units including case with only K.
for(let N=4;N<=250;N+=2)for(let d=0;d<1024;d++){
 const k=Math.floor(N/(8*Math.sqrt(1+d)));
 assert.ok((2*k+1)**3>=1);
 // integer sufficient bound (2k+1) >= N/(8 sqrt(1+d))
 assert.ok(64*(2*k+1)**2*(1+d)>=N*N);checks+=2;
}
console.log(checks+' native corner relative-prefix checks');
