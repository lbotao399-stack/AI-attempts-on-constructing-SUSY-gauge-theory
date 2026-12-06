// Exact weighted-refresh regression, all comparisons in integer arithmetic.
const M=8,N=1<<M, C=4,D=18n;
const range=n=>Array.from({length:n},(_,i)=>i);
const pc=x=>x?1+pc(x&(x-1)):0;
const subset=(s)=>range(1<<M).filter(t=>(s&t)===t);
const pow=(b,k)=>b**BigInt(k);
let checks=0;
for(let f=0;f<12;f++){
 const bitw=range(M).map(i=>((i+f)%3===0?[2n,1n]:[1n,2n]));
 const p=range(N).map(x=>bitw.reduce((a,v,i)=>a*v[(x>>i)&1],1n));
 const h=range(N).map(x=>BigInt(17+((13*x+17*f+pc(x)*x)%31)));
 const v=range(N).map(x=>BigInt(((43*x+23*f+7*pc(x)*x)%53)-26));
 const w=h.map((hx,x)=>hx*v[x]);
 const abs=x=>x<0n?-x:x, norm=a=>a.reduce((s,y,x)=>s+p[x]*abs(y),0n);
 const hn=a=>norm(a.map((y,x)=>y*h[x]));
 const H=norm(w);
 const K=range(C).map(c=>1+(c+f)%2);
 const A=range(C).map(c=> K[c]===1?[1<<(2*c),2<<(2*c)]:[3<<(2*c)]);
 const avg=(a,x,s)=>subset(s).reduce((tot,t)=>tot+pterm(t,s)*a[(x&~s)|t],0n);
 const pterm=(x,s)=>bitw.reduce((a,v,i)=>s&(1<<i)?a*v[(x>>i)&1]:a,1n);
 const T=(a,c)=>range(N).map(x=>A[c].reduce((z,s)=>z+avg(a,x,s),0n)*D/(BigInt(A[c].length)*pow(3n,K[c])));
 const R=(a,c)=>T(a,c).map((b,x)=>D*a[x]-b);
 const Q=(a,i)=>range(N).map(x=>3n*a[x]-avg(a,x,1<<i));
 const eps=range(C).map(c=>{
   let n=1n,d=1n;
   for(const x of range(N)) for(const i of [2*c,2*c+1]){
      const y=x^(1<<i);if(h[x]*d>h[y]*n){n=h[x];d=h[y];}
   }
   return [pow(n,K[c]),pow(d,K[c])];
 });
 for(let s=1;s<16;s++){
   const J=range(C).filter(c=>s&(1<<c)),j=J.length;
   const rn=J.reduce((a,c)=>a*eps[c][0],1n), rd=J.reduce((a,c)=>a*eps[c][1],1n);
   const rv=J.reduce(R,v), rw=J.reduce(R,w);
   const diff=rw.map((b,x)=>b-h[x]*rv[x]);
   if(norm(diff)*rd>(pow(2n,j)-1n)*(rn-rd)*H*pow(D,j))throw Error("commutator");
   const tuples=range(1<<j).map(t=>J.map((c,k)=>2*c+((t>>k)&1)));
   const ln=tuples.reduce((a,B)=>a+hn(B.reduce(Q,v)),0n)*J.reduce((a,c)=>a*BigInt(K[c]),1n);
   const ld=pow(6n,j);
   if(hn(rv)*rd*ld>pow(D,j)*rn*ln)throw Error("weighted telescope");
   if(norm(rw)*rd*ld>pow(D,j)*(rn*ln+(pow(2n,j)-1n)*(rn-rd)*H*ld))throw Error("combined residual");
   checks+=3;
 }
}
// Verify the positive scalar derivative kernel and sqrt(k)/tau bound.
for(let k=1n;k<=12n;k++)for(let a=1n;a<=25n;a++)for(let b=1n;b<=12n;b++){
 const qn=b,qd=a+b, z=qd**k, r=qn**k, m=z-r;
 let sum=0n;for(let j=0n;j<k;j++)sum+=qn**j*qd**(k-j-1n);
 if(sum*a!==m || m*b>k*a*z || m*m*b>k*a*z*z)throw Error("scalar kernel");
 checks+=3;
}
console.log(`${checks} exact checks passed (540 weighted refresh inequalities and 10,800 scalar-kernel checks).`);
