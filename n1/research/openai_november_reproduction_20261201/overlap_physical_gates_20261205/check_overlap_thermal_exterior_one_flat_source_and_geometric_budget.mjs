const p=1009,mod=x=>(x%p+p)%p;
const inv=x=>{if(!mod(x))throw Error('zero inverse');let a=mod(x),z=1;for(let s=p-2;s;s>>=1,a=mod(a*a))if(s&1)z=mod(z*a);return z;};
const op=(a,b)=>a.map((x,i)=>mod(x+b[i]));
const conj=a=>[a[0],mod(-a[1]),mod(-a[2]),mod(-a[3])];
const mul=([a,b,c,d],[e,f,g,h])=>[
 a*e-b*f-c*g-d*h,
 a*f+b*e+c*h-d*g,
 a*g-b*h+c*e+d*f,
 a*h+b*g-c*f+d*e
].map(mod);
const axis=(r,i)=>{const v=[1-r*r,0,0,0];v[i]=2*r;return v.map(x=>mod(x*inv(1+r*r)));};
const cmm=(a,b)=>mul(mul(mul(a,b),conj(a)),conj(b));
const cl=(a,b)=>[cmm(a,b),cmm(b,conj(a)),cmm(conj(a),conj(b)),cmm(conj(b),a)].reduce(op,[0,0,0,0]);
let n=0;const ok=z=>{if(!z)throw Error("exact fixture "+n);++n;};
for(let i=1;i<=3;i++)for(let j=1;j<=3;j++)if(i!==j)for(let a=0;a<=39;a++)for(let b=1;b<=39;b++){
 const x=axis(a,i),y=axis(b,j),R=cl(x,y);
 const k=6-i-j,eps=((i===1&&j===2)||(i===2&&j===3)||(i===3&&j===1))?1:-1;
 ok(R[i]===0&&R[j]===0);
 ok(R[k]===mod(eps*8*x[0]*x[i]*y[0]*y[j]));
 if(a===0)ok(R.slice(1).every(v=>v===0));
}
// Compare squared geometric/arithmetic budget ratio and exact AM/GM
// minimizer for rational-square positive row energies.
for(let u=1n;u<=21n;u++)for(let v=u;v<=23n;v++)for(let a=1n;a<=19n;a++){
 const R=u*u,S=v*v;
 ok(4n*R*S<=(R+S)**2n);
 ok(4n*R*S*S<=4n*R*(R+S)**2n);
 // q=a/u, q^-1=u/a, tested with common denominator a*u.
 ok(a*a*R+u*u*S>=2n*u*v*a*u);
}
console.log(n+" exact original-clover and geometric source-budget checks");
