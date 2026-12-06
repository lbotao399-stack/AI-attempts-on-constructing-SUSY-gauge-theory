// Exact replay of the normalized moment-coordinate algebra.
// Run with Node as an ES module. No dependencies and no floating-point tests.
const max = 22;
const fac = n => {let r=1n; for(let i=2;i<=n;i++) r*=BigInt(i); return r;};
const bin = (n,k) => k<0 || k>n ? 0n : fac(n)/(fac(k)*fac(n-k));
const D=fac(2*max+1);
const coeff=Array.from({length:max+1},(_,q)=>Array.from({length:q+1},(_,j)=>
  ((q-j)%2 ? -1n:1n)*bin(q,j)*bin(q+j,j)));
let n=0;
function check(b,label){if(!b)throw Error(label);n++;}
for(let q=0;q<=max;q++){
  const L=coeff[q];
  for(let p=0;p<=max;p++){
    let integral=0n;
    for(let j=0;j<L.length;j++) for(let k=0;k<coeff[p].length;k++)
      integral+=L[j]*coeff[p][k]*(D/BigInt(j+k+1));
    check(integral===(p===q ? D/BigInt(2*q+1) : 0n),"Gram");
  }
  for(let k=0;k<=max;k++){
    let integral=0n;
    for(let j=0;j<L.length;j++) integral+=L[j]*(D/BigInt(j+k+1));
    const expected=k<q ? 0n : D*fac(k)*fac(k)/(fac(k-q)*fac(k+q+1));
    check(integral===expected,"monomial moment");
  }
  const abs=x=>x<0n ? -x : x;
  const size=L.reduce((x,y)=>x+abs(y),0n);
  check(size<=8n**BigInt(q),"coefficient bound");
  const left=L[0];
  const right=L.reduce((x,y)=>x+y,0n);
  check(left===(q%2 ? -1n:1n) && right===1n,"endpoints");
}
console.log(n+" exact Legendre checks");
