// Integer finite transport fixtures for the two-Haar-cut native cancellation.
const P=1009, q=x=>((x%P)+P)%P, i2=(P+1)/2, range=n=>Array.from({length:n},(_,i)=>i);
const Id=[1,0,0,0], nq=a=>a.map(x=>q(-x)), cq=([a,b,c,d])=>[a,q(-b),q(-c),q(-d)];
const mul=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e].map(q);
const G=[];for(let k=0;k<4;k++)for(const s of [1,-1])G.push(range(4).map(i=>i===k?q(s):0));
for(let m=0;m<16;m++)G.push(range(4).map(i=>q((m>>i&1?1:-1)*i2)));
const pows=(x,n)=>n<0?pows(cq(x),-n):range(n).reduce(a=>mul(a,x),Id);
const basis=i=>range(4).map(j=>j===i+1?1:0);
const Ad=x=>{const C=range(3).map(i=>mul(mul(x,basis(i)),cq(x)).slice(1));return range(9).map(k=>C[k%3][Math.floor(k/3)]);};
const same=(a,b)=>a.every((x,i)=>x===b[i]), zero=Array(9).fill(0), plus=(a,b)=>a.map((x,i)=>q(x+b[i]));
const sum=(h)=>h.reduce(plus,zero);
const mm=(a,b)=>range(9).map(k=>q(range(3).reduce((y,t)=>y+a[3*Math.floor(k/3)+t]*b[3*t+k%3],0)));
const tt=a=>range(9).map(k=>a[3*(k%3)+Math.floor(k/3)]);
let n=0;const check=b=>{if(!b)throw Error("two-cut native transport fixture");n++};
const index=new Set(G.map(a=>a.join(",")));check(index.size===24);
for(const a of G){check(same(mul(a,cq(a)),Id));for(const b of G){check(index.has(mul(a,b).join(",")));check(same(Ad(mul(a,b)),mm(Ad(a),Ad(b))));}}
check(same(sum(G.map(Ad)),zero));
const time=24, cut=[0,12], reset=6;const dist=(x,y)=>Math.min((x-y+time)%time,(y-x+time)%time);
for(let c=0;c<2;c++) {
 const local=t=>dist(t,cut[c])<=4||dist(t,(cut[c]+1)%time)<=4;
 check(local(c===0?2:11));check(!local(reset));check(!local(reset+1));check(!local(cut[1-c]));
 for(let seed=0;seed<15;seed++)for(let w=-6;w<=6;w++)for(const rev of [true,false]){
   const get=(r,h)=>{
     const raw=range(time).map(t=>t===reset?r:t===cut[1-c]?h:G[(seed*11+t*13+t*t)%24]);
     const f=t=>{
       const x=(cut[c]+t)%time,y=raw[x];return x===12?nq(y):y; // native sign changes no SO(3) rotation
     };
     let all=range(time).reduce((a,t)=>mul(a,f(t)),Id);
     if(rev)all=cq(all);
     return Ad(mul(mul(f(0),pows(all,w)),f(1)));
   };
   let paired=0;const expected=sum(G.map(r=>get(r,G[0])));
   for(const h of G){
     const avg=sum(G.map(r=>get(r,h)));check(same(avg,expected));
     const other=rev?tt(Ad(h)):Ad(h);paired=q(paired+avg.reduce((t,x,k)=>t+x*other[k],0));
   }
   check(paired===0);
 }
}
// An actual one-chord plaquette has a nonzero scalar deficit in the fixture (unit quaternion).
const chord=G.find(x=>x[0]===i2);check(!!chord);check(q(1-chord[0])!==0);
// Exact Haar cosine polynomial reduction for the no-reset winding selector.
const Cpoly=[[1],[0,1]];
for(let k=1;k<=100;k++){
 const c=Array(k+2).fill(0);Cpoly[k].forEach((v,j)=>c[j+1]=q(c[j+1]+2*v));
 Cpoly[k-1].forEach((v,j)=>c[j]=q(c[j]-v));Cpoly.push(c);
}
const cp=k=>Cpoly[Math.abs(k)];
const pcm=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);a.forEach((v,i)=>b.forEach((u,j)=>c[i+j]=q(c[i+j]+v*u)));return c;};
const hrM=(j)=>{
 // Haar class pushforward: theta has (1-cos(theta)) dtheta/pi.
 let a=1;
 if(j%2===0){for(let k=2;k<=j;k+=2)a=q(a*(k-1)*powscalar(k,P-2));}
 else {for(let k=2;k<=j+1;k+=2)a=q(a*(k-1)*powscalar(k,P-2));a=q(-a);}
 return a;
};
function powscalar(a,k){let b=1;while(k){if(k&1)b=q(a*b);a=q(a*a);k>>=1;}return b;}
const EPoly=c=>q(c.reduce((a,v,j)=>a+v*hrM(j),0));
for(let k=-99;k<=99;k++){
 const m=Math.abs(k),cm=EPoly(cp(k)),mix=EPoly(pcm(cp(k),[0,1]));
 const sq=q(powscalar(3,P-2)*(1+2*cm+2*hrM(1)+4*mix));
 const a=q(powscalar(3,P-2)*(EPoly(cp(k-1))-EPoly(cp(k+1))));
 const sym=q(2*powscalar(15,P-2)*(1-cm-hrM(1)+mix));
 const inv3=powscalar(3,P-2),inv6=powscalar(6,P-2),inv5=powscalar(5,P-2);
 check(sq===q(m===1?inv3:m===2?-inv3:0));
 check(a===q(Math.sign(k)*(m===1?inv3:m===2?-inv6:0)));
 check(sym===q(m===1?inv3:m===2?inv6:m>=3?inv5:0));
}
console.log(`${n} exact quaternion, sector and ordered reset checks passed.`);
