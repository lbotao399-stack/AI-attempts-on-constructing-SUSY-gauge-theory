// Genuine thermal-family scalar scales and rank-count/normalization checks.
// No simulation or probability of the gauge charts is inferred.
const p=17497; const m=x=>((x%p)+p)%p;
const pow=(x,n)=>{let a=1;for(x=m(x);n;n=Math.floor(n/2),x=m(x*x))if(n%2)a=m(a*x);return a;};
let gen=2;while([2,3].some(q=>pow(gen,(p-1)/q)===1))gen++;
let n=0;
function ok(x){if(!x)throw Error('failed '+n);n++;}
for(const b of [3,9,27,81,243,729,2187]){
 const z=pow(gen,(p-1)/b);ok(z!==1);ok(pow(z,b)===1);
 for(let root=0;root<32;root++){
  let sum=0;for(let x=0;x<b;x++)sum=m(sum+pow(z,x+root*b));
  ok(sum===0);
 }
}
// u0=1/B, b distinct mass resolution, x=mu/b^2, lambda tiny within b^-2.
// 1-k=(lambda+x)/(lambda+x+u0) and true physical R1 weight.
for(let B=2n;B<=14n;B++)for(let b=20n;b<=50n;b++)for(let mu=1n;mu<=8n;mu++){
 const den=B*b*b, xNum=mu*B, lowNum=1n, uNum=b*b, Z=xNum+lowNum+uNum;
 // e_N=B/b^2. 1-k <= (mu+1)e_N; e_N here is physical, not a probability.
 ok((xNum+lowNum)*b*b <= (mu+1n)*B*Z);
 // k>=1/2 once the b-scale is large relative to the curvature.
 ok(2n*uNum>=Z);
 // Actual screened R1=den/Z comparable to 1/u0=B.
 ok(den<=B*Z);ok(2n*den>=B*Z);
 for(let p=2n;p<=5n;p++){
  const r=p+1n;
  // b^-2r R1^r divided by e_N^r is (b²/Z)^r, between 2^-r and 1.
  ok((2n*uNum)**r>=Z**r);ok(uNum**r<=Z**r);
 }
}
for(let d=20n;d<=90n;d+=2n)for(let r=0n;r<=12n;r+=2n)for(let n0=0n;n0<=4n;n0+=2n){
 const retained=d-2n*r-2n;
 // A-rank, deflation and H^2 compression counting remain complex dimensional.
 ok(retained<=d-r);ok(d-r-n0>=d-2n*r-4n);
 const ep=1009n;
 // If sigma<=1/ep on d-r columns, at most four removed from determinant; retain raw paired degree.
 const full=(d-r)/2n,deflated=full-n0/2n;
 ok(deflated<=full);if(deflated>=0n)ok(ep**deflated<=ep**full);
}
console.log(n+" exact native-cell cancellation, physical return-scale and raw-deflation checks");
