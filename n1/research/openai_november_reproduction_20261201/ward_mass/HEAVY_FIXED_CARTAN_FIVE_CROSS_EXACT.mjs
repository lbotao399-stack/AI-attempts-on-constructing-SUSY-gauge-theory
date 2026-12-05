
const U=2n**15n*24n;
const J=(a=0n,b=0n)=>[BigInt(a),BigInt(b)];
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]], sc=(x,a)=>[x[0]*BigInt(a),x[1]*BigInt(a)];
const div=(x,a)=>{const d=BigInt(a); if(x.some(y=>y%d))throw Error('nonexact division');return x.map(y=>y/d)};
const mul=(x,y)=>[x[0]*y[0],x[0]*y[1]+x[1]*y[0]];
const r=(a,b=1)=>{const n=BigInt(a)*U,d=BigInt(b);if(n%d)throw Error('off scale');return n/d};
const sum=(n,f)=>Array.from({length:n},(_,i)=>f(i)).reduce(add,J());
const eps=(c,a,d)=>c===d||a===d||c===a?0:c===(a+2)%3?1:-1;
const rot=(q,c,d,s)=>c===d?0:2*s*eps(c,3-c-d,d)*q[3-c-d];
const T=12,A=0,B=1,S1=2,S2=3,centers=[0,T,4,8];
const at=(tag,t,x)=>({tag,t,x});
const sites=[0,T-1,4,8].flatMap((t,tag)=>[at(tag,t,0),at(tag,t,1)]);
let mask, shortOnly=false, rjet=true;
const D=Object.fromEntries([[0,1],[0,2],[1,3]].map(([a,b])=>[a+','+b,a===0&&b===1?1:3]));
const Dscale=(a,b)=>D[[a,b].sort((x,y)=>x-y).join(',')];
const eta=j=>j%2?-1:1;
function long(a,b,neu=false){
 if(!mask(a.tag,b.tag))return (neu?Array(5):Array(4)).fill(J());
 const x=a.x-b.x,t=a.t-b.t;
 const d=Math.abs(t)-Math.abs(centers[a.tag]-centers[b.tag]),s=Dscale(a.tag,b.tag)||1;
 const fac=u=>d+4>=0?div(u,2n**BigInt(d+4)):sc(u,2n**BigInt(-d-4));
 const q=neu?[J(r(-6),r(s*(36*d-3),4)),J(),J(0,r(-18*s)),J(0,r(12*s)),J(0,r(12*s))]:
 [J(0,r(3*s)),J(r(-3,2),r(s*(18*d-6+9*x*x),8)),J(0,r(3*s*x,2)),J(0,r(3*s))];
 if(!neu&&t<0)[q[0],q[1]]=[q[1],q[0]];
 return q.map(fac);
}
const inv=(a,b)=>{const [p,m,f]=long(a,b);return [[p,f],[f,m]]};
const transverse=(a,b)=>long(a,b)[3];
const siteId=i=>[Math.floor(i/3),0,i%3];
const tv=(axes,mag,i,u,c,j,w,d)=>{
 const b=j^1;
 const v=mag?Array.from({length:2},(_,z)=>sc(transverse(i,sites[b]),z===1-u?2:0)):inv(i,sites[b])[u];
 return sc(div(sum(2,z=>sc(v[z],z===w?1:j%2?-1:1)),2),-rot(axes[j>>1],c,d,j%2?1:-1));
};
function perm(n){
 const a=[];const go=(l,left)=>{if(!left.length){let s=1;for(let i=0;i<l.length;i++)for(let j=i+1;j<l.length;j++)if(l[i]>l[j])s=-s;a.push([l,s]);return;}
 for(const v of left)go([...l,v],left.filter(x=>x!==v));};go([],Array.from({length:n},(_,i)=>i));return a;
}
const P3=perm(3),P5=perm(5);
const cases=[[T-1,-1,T-2,0,0,1],[T-1,1,T,0,0,1],[T-1,0,T-1,1,1,1],
 [T,0,T,0,1,-1],[T,-1,T-1,1,0,1],[T+1,-1,T,0,0,-1]];
const unit=(n,c)=>Array.from({length:n},(_,k)=>k===c?1:0);
const ids=n=>Array.from({length:n},(_,i)=>i);
function calc(K,n1,n2){
 mask=K===2?(a,b)=>a!==b&&a<2&&b<2:(a,b)=>a!==b&&((a+b===1)||(a+b===2)||(a+b===4&&a*b===3));
 const rt=ids(K).concat([B]),ct=ids(K).concat([A]); const p=(K===2?P3:P5).filter(([q])=>q.every((j,i)=>mask(rt[i],ct[j]))), Dm=6*K;
 const choices=Array.from({length:K},(_,i)=>ids(6).map(k=>k+6*i)).reduce((L,a)=>L.flatMap(l=>a.map(x=>[...l,x])),[[]]);
 const rows=Object.fromEntries([T-1,T,T+1].map(t=>[t,ids(2).map(()=>ids(4).map(()=>J()))]));
 for(const u of ids(3).map(c=>unit(3,c)))for(const v of ids(3).map(c=>unit(3,c))){
  const axes=[u,v,n1,n2];
  const W=ids(Dm).map(i=>ids(Dm).map(j=>{
   const [av,h,c]=siteId(i),[bv,w,d]=siteId(j);
   return add(tv(axes,0,sites[av],0,c,bv,w,d),sc(tv(axes,0,sites[av],1,c,bv,w,d),eta(av)));
  }));
  for(const [lag,r,s,L,R,sgn] of cases)for(const iu of [0,1]){
   const v0=R?iu:1-iu,sig=iu===0?1:-1,vv=L?iu:1-iu;
   const Bs=ids(Dm).map(j=>{const [av,w,c]=siteId(j);
    const row=h=>sum(2,y=>R?sc(transverse(sites[av],at(A,r,y)),h===1-v0?-2:0):sc(inv(sites[av],at(A,r,y))[h][v0],iu?-1:1));
    return sc(add(row(0),sc(row(1),eta(av))),u[c]);
   });
   const Tt=ids(Dm).map(j=>{const [bv,w,d]=siteId(j);
    return sc(sum(2,y=>sum(3,c=>sc(tv(axes,L,at(B,s,y),vv,c,bv,w,d),v[c]))),L?1:sig);
   });
   const nu=long(at(B,s,0),at(A,r,0),true), color=u.reduce((z,a,i)=>z+a*v[i],0);
   const f=sc(L===R?sc(nu[L?(iu===0?1:2):(iu===0?0:3)],L?4:1):sc(nu[4],2*sig*(L?1:-1)),color);
   let total=J();
   for(const idx of choices){ 
    const mat=idx.map(i=>idx.map(j=>W[i][j]).concat([Bs[i]])).concat([idx.map(j=>Tt[j]).concat([f])]);
    for(const [as,sg] of p){
      let d=J(1);
      for(let i=0;i<as.length;i++){
       const x=mat[i][as[i]];if(x[0]===0n&&x[1]===0n){d=J();break;}
       d=mul(d,x); if(d[0]===0n&&d[1]===0n)break;
      }
      total=add(total,sc(d,sg));
    }
   }
   rows[lag][iu][2*L+R]=add(rows[lag][iu][2*L+R],sc(total,sgn));
  }
 }
 const ef=(t,u)=>add(...rows[t][u].slice(0,2)),bf=(t,u)=>add(...rows[t][u].slice(2));
 const g=(eu,u)=>add(bf(eu,u),sc(ef(eu,u),-1));
 const d=(a,b)=>add(a,sc(b,-1));
 const R=[...[0,1].map(u=>d(ef(T+1,u),ef(T-1,u))),...[0,1].map(u=>d(g(T+1,u),g(T-1,u))),...rows[T].map(a=>a.reduce(add,J())).map(z=>sc(z,2))];
 return {rows,R,den:18n*U**BigInt(K+1)}; // 9 for independent angles,2 for common difference
}

const two=calc(2,[1,0,0],[1,0,0]),same=calc(4,[1,0,0],[1,0,0]),opp=calc(4,[1,0,0],[-1,0,0]),orth=calc(4,[1,0,0],[0,1,0]);
let checks=0;
const jets=[[two,81n,512n,157n,-24n,88n,256n,-128n],[same,243n,32768n,539n,-12n,44n,512n,-64n]];
// First four derivative ratios use /24; last two use /72.
for(const [o,p,q,d0,d1,d3,d4,d5] of jets){
 const a=o.R[0][0];
 if(a*q!==p*o.den)throw Error('cold axis normalization');
 const R0=[a,0n,-a,0n,0n,0n], R1=[3n*d0,3n*d1,-3n*d0,3n*d3,d4,d5];
 for(let j=0;j<6;j++){
  if(o.R[j][0]!==R0[j]||o.R[j][1]*72n!==R1[j]*a)throw Error('cold five/direct spin coefficient');
  checks+=2;
 }
 checks++;
}
for(let i=0;i<6;i++)for(let j=0;j<2;j++){
 if(opp.R[i][j]!==-same.R[i][j]||orth.R[i][j]!==0n)throw Error('Cartan angle controls');
 checks+=2;
}
const A3=two.R[0][0],A5=same.R[0][0];
if(A5*two.den*64n!==A3*same.den*3n)throw Error('exact balance ratio');
const ratio=[2n,-3n]; // multiply common A3/2; A3 + A5 physical return at −3A3/2
const E=ratio[0]+ratio[1], M=2n*ratio[0]+ratio[1];
if(E!==-1n||M!==1n||E*M>=0n)throw Error('wedge reversal');
checks+=3;

console.log(JSON.stringify({checks,two,same,opp,orth},(_,x)=>typeof x==='bigint'?String(x):x));
