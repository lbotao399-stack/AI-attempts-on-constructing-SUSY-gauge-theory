import assert from 'node:assert/strict';
let checks=0;const ok=x=>{assert(x);checks++};
const gcd=(x,y)=>y?gcd(y,x%y):x<0n?-x:x;
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g];}
const A=([a,b],[c,d])=>Q(a*d+c*b,b*d), M=([a,b],[c,d])=>Q(a*c,b*d);
const N=([a,b])=>[-a,b], E=([a,b],[c,d])=>a*d===c*b,L=([a,b],[c,d])=>a*d<c*b;
const z=Q(0),o=Q(1),sum=xs=>xs.reduce(A,z);
const fact=n=>{let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f;};
const bin=(n,k)=>fact(n)/(fact(k)*fact(n-k));
const leg=[[o],[z,o]];
for(let n=1;n<20;n++){
 const p=leg[n],b=leg[n-1];
 leg.push(Array.from({length:n+2},(_,i)=>A(M(Q(2*n+1,n+1),p[i-1]??z),M(Q(-n,n+1),b[i]??z))));
}
const mu=n=>n%2?z:Q(1,n+1);
const mom=leg.map(p=>Array.from({length:21},(_,k)=>sum(p.map((x,i)=>M(x,mu(i+k)))))); 
for(let n=0;n<=20;n++){
 const p=leg[n];
 ok(E(sum(p),o));
 ok(E(p[0],n%2?z:Q((-1n)**BigInt(n/2)*bin(n,n/2),4n**BigInt(n/2))));
 for(let j=0;j<n;j++)ok(E(mom[n][j],z));
 ok(E(sum(p.map((x,i)=>M(x,mom[n][i]))),Q(1,2*n+1)));
}
// Apply the complete total-degree three-variable reproducing kernel to
// a complete degree-eight monomial basis at (-1,0,0).
for(let a=0;a<=8;a++)for(let b=0;a+b<=8;b++)for(let c=0;a+b+c<=8;c++){
 let exact=z;
 for(let i=0;i<=a;i++)for(let j=0;j<=b;j++)for(let k=0;k<=c;k++){
  const t=M(Q((-1n)**BigInt(i)*BigInt((2*i+1)*(2*j+1)*(2*k+1))),M(leg[j][0],leg[k][0]));
  exact=A(exact,M(t,M(mom[i][a],M(mom[j][b],mom[k][c]))));
 }
 ok(E(exact,b||c?z:Q((-1n)**BigInt(a))));
}
const makeK=d=>{
 let s=z;
 for(let i=0;i<=2*d;i++)for(let j=0;i+2*j<=2*d;j++)for(let k=0;i+2*j+2*k<=2*d;k++)
  s=A(s,Q(BigInt((2*i+1)*(4*j+1)*(4*k+1))*bin(2*j,j)*bin(2*k,k),4n**BigInt(j+k)));
 return s;
};
ok(E(makeK(8),Q(1063845888,65536)));
ok(E(makeK(10),Q(45964328960,1048576)));
ok(E(makeK(8),Q(16233)));ok(E(makeK(10),Q(43835)));
const ep=Array.from({length:5},(_,i)=>Q(1,fact(i)));
ok(L(A(sum(ep),Q(1,100)),Q(11,4)));
ok(L(M(M(Q(22,7),Q(22,7)),Q(11,8)),Q(14)));
let t=o,e=o;
for(let j=1;j<=22;j++){t=M(t,Q(717,200*j));e=A(e,t);}
ok(L(Q(36),e)); // beta < 4*717/200 = 14.34
ok(L(A(M(Q(12),Q(1434,100)),Q(11)),Q(184)));
ok(L(A(M(Q(12),Q(1434,100)),Q(13)),Q(186)));
ok(14n*16233n*184n*14n*1000n<10n**12n);
ok(14n*43835n*186n*14n*500n<10n**12n);
ok(L(Q(4,9),o)); // Haar cap constant 4/(3 pi)<4/9<1.
const v=(q)=>q.slice(1);
const bar=([w,x,y,z])=>[w,-x,-y,-z];
const mul=([w,x,y,z],[a,b,c,d])=>[w*a-x*b-y*c-z*d,w*b+x*a+y*d-z*c,w*c-x*d+y*a+z*b,w*d+x*c-y*b+z*a];
const norm=q=>q.reduce((a,b)=>a+b*b,0n);
const rot=(q,x)=>v(mul(mul(q,[0n,...x]),bar(q)));
for(let i=0;i<191;i++){
 const q=[i+1,i%13-6,i%9-4,(i*i)%17-8].map(BigInt);
 const p=[i%19+1,i%7-3,i%11-5,i%15-7].map(BigInt);
 const x=v(mul(bar(p),q));
 const y=rot(q,x),yp=rot(p,x);
 ok(y.every((w,j)=>w*norm(p)===yp[j]*norm(q)));
}
const side=36, rd=x=>(x+side)%side;
const owners=Array.from({length:2*side**2},()=>0);
const idx=(d,x,y)=>((d*side+rd(x))*side+rd(y));
for(let x=0;x<side;x+=2)for(let y=0;y<side;y+=2)for(const [d,a,b] of [[0,x,y],[1,x+1,y],[0,x,y+1],[1,x,y]])owners[idx(d,a,b)]++;
for(let x=0;x<side;x++)for(let y=0;y<side;y++){
 ok(owners[idx(0,x,y)]===+(x%2===0));
 ok(owners[idx(1,x,y)]===+(y%2===0));
}
ok(side**4/4-6*26===419748);
ok(419748*2===839496&&419748*3===1259244);
ok(14n*43835n*10n<3n*128n**3n);
ok(13n**2n*25n**2n<2n*10n**2n*23n**2n);
console.log(checks,'exact native Ward absolute-coverage checks');
