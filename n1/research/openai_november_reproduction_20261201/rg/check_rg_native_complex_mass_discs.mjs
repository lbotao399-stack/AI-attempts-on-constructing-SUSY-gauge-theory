// Exact finite checks of real moment bounds, triangular mass averaging and signed restoration.
const check=(b)=>{if(!b)throw Error("identity");count++}; let count=0;
const abs=(a)=>a<0n?-a:a;
for(let n=4;n<=32;n++)for(let r=1;4*r<=n;r++){
 const V=Array.from({length:n+1},(_,i)=>BigInt((i*i+2*n*i+3*r)%23));
 const mid=Array.from({length:Math.floor(3*n/4)-Math.ceil(n/4)+1},(_,i)=>i+Math.ceil(n/4));
 const b=mid.map(s=>{let u=0n;for(let j=-r;j<=r;j++)u+=BigInt(r-Math.abs(j))*V[s+j];return u});
 const tot=V.reduce((a,z)=>a+z,0n);
 check(b.reduce((a,z)=>a+z,0n)<=BigInt(r*r)*tot);
 check(b.filter(x=>x*BigInt(mid.length)<=2n*BigInt(r*r)*tot).length*2>=mid.length);
 for(let j=0;j<mid.length;j++)for(let x=-r;x<=r;x++){
  let val=0n;for(let u=0;u<=Math.abs(x);u++)val+=BigInt(Math.abs(x)-u)*V[mid[j]+(x<0?-u:u)];
  check(val<=b[j]);
 }
}
// For a rational e^w=A/B>=1, e^-w>=1-w is represented by the universal
// exponential Taylor domination at rational polynomial truncation when w>=0.
let fact=[1n];for(let i=1;i<=20;i++)fact.push(fact[i-1]*BigInt(i));
for(let a=0n;a<=60n;a++)for(let b=1n;b<=19n;b++)for(let t=2;t<=15;t+=2){
 const denominator=fact[t]*b**BigInt(t);
 let P=0n,Q=0n;
 for(let n=0;n<=t;n++){
  const term=a**BigInt(n)*b**BigInt(t-n)*fact[t]/fact[n];
  P+=term;Q+=n%2?-term:term;
 }
 // Even Taylor approximant to e^-w lies at or above its tangent.
 check(Q>=denominator-a*(denominator/b));
 check(P-denominator-a*(denominator/b)<=P+Q-2n*denominator);
}
for(let a=-12n;a<=12n;a++)for(let b=-12n;b<=12n;b++)for(let r=1n;r<=18n;r++){
 if(a*a+b*b>r*r)continue;
 const t=8, e=fact[t];let re=0n,im=0n,pr=1n,pi=0n, bound=0n;
 for(let k=1;k<=t;k++){
   [pr,pi]=[pr*a-pi*b,pr*b+pi*a];
   if(k>=2){re+=pr*e/fact[k];im+=pi*e/fact[k];bound+=r**BigInt(k)*e/fact[k];}
 }
 check(re*re+im*im<=bound*bound);
}
for(let a=1n;a<=20n;a++)for(let b=1n;b<=17n;b++){
 const p=[a,b,a+b],g=[2n,4n,7n],f=[3n,5n,11n],d=[1n,-2n,4n];
 const old=d.reduce((s,v,i)=>s+p[i]*v*g[i]*f[i],0n);
 const q=p.map((v,i)=>v*g[i]);
 const tilted=q.reduce((s,x)=>s+x,0n), normal=p.reduce((s,x)=>s+x,0n);
 const diag=d.reduce((s,v,i)=>s+abs(v)*q[i],0n);
 // Verify weighted tail scaling against an upper amplitude independent of the tilt.
 check(abs(old)<=11n*diag && diag<=4n*tilted && tilted<=7n*normal);
}
console.log(count+" exact discrete triangular average, Taylor domination, and shifted-weight comparisons");