const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
class Q{constructor(n,d=1n){if(d<0n){n=-n;d=-d}const g=gcd(n,d);this.n=n/g;this.d=d/g}
 add(b){return new Q(this.n*b.d+b.n*this.d,this.d*b.d)}
 sub(b){return this.add(new Q(-b.n,b.d))} mul(b){return new Q(this.n*b.n,this.d*b.d)}
 sq(){return this.mul(this)} le(b){return this.n*b.d<=b.n*this.d} eq(b){return this.n===b.n&&this.d===b.d}}
const q=(n,d)=>new Q(BigInt(n),d===undefined?1n:BigInt(d)),zero=q(0),one=q(1);
const sum=A=>A.reduce((s,x)=>s.add(x),zero);
const unit=(x,y)=>[q(2n*x*y,x*x+y*y),q(y*y-x*x,x*x+y*y)];
const hd=(R,S)=>sum(R.map((r,i)=>r.sub(S[i]).sq()));
let checks=0;const ok=x=>{if(!x)throw Error("exact check "+checks);++checks;};
for(let a=0n;a<=13n;a++)for(let b=0n;b<=13n;b++)for(let c=0n;c<=13n;c++)for(let d=0n;d<=13n;d++){
 const p=unit(a,13n),v=unit(b,13n),R=[unit(c,13n),unit(d,13n)],
 S=[unit((a+c)%14n,13n),unit((b+d)%14n,13n)];
 const jointp=p.flatMap((r,i)=>R[i].map(x=>r.mul(x)));
 const jointq=v.flatMap((r,i)=>S[i].map(x=>r.mul(x)));
 const h=hd(jointp,jointq),m=hd(p,v),cond=R.map((rr,i)=>hd(rr,S[i]));
 ok(sum(jointp.map(x=>x.sq())).eq(one)&&sum(jointq.map(x=>x.sq())).eq(one));
 ok(h.eq(m.add(sum(cond.map((x,i)=>x.mul(p[i]).mul(v[i]))))));
 ok(sum(cond.map((x,i)=>x.mul(p[i].sq()))).le(q(8).mul(h)));
}
for(let a=0n;a<=32n;a++)for(let b=0n;b<=32n;b++){
 const delta=abs(a*a-b*b),h=(a-b)**2n;
 ok(h<=delta);if(a!==0n)ok(h*a*a<=delta*delta);
}

// Square-root-rational Markov fixtures include exact singular prefix
// transitions and a high-likelihood stopped path.
for(let f=0n;f<=8n;f++)for(let g=0n;g<=8n;g++){
 let full=zero,stopmass=zero,tv2=zero,Sbudget=zero,exactActive=zero;
 function walk(i,prev,p,qu,qs,stopped){
  if(i===5){
   full=full.add(p.sub(qs).sq());
   if(stopped)stopmass=stopmass.add(qs.sq());
   const diff=qu.sq().sub(qs.sq());
   tv2=tv2.add(diff.le(zero)?zero.sub(diff):diff);
   return;
  }
  const U=unit((f+BigInt(i)+BigInt(prev))%9n,8n), W=unit((g+BigInt(i)*2n+BigInt(prev))%9n,8n);
  const he=hd(U,W);
  Sbudget=Sbudget.add(p.sq().mul(he));
  if(!stopped)exactActive=exactActive.add(p.mul(qs).mul(he));
  for(let j=0;j<2;j++){
   const np=p.mul(U[j]),nq=qu.mul(W[j]),ns=qs.mul(stopped?U[j]:W[j]);
   // Compare square-root likelihood with 2, safely even NP=0.
   const nextStop=stopped||!ns.le(q(2).mul(np));
   walk(i+1,j,np,nq,ns,nextStop);
  }
 }
 walk(0,0,one,one,one,false);
 ok(full.eq(exactActive));ok(full.le(q(2).mul(Sbudget)));
 ok(stopmass.le(q(4).mul(full)));ok(tv2.le(q(2).mul(stopmass)));
}

console.log(checks+" exact nodal Hellinger/disintegration and stopped-path checks");
