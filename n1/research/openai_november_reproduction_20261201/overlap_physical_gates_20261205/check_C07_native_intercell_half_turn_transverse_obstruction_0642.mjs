// Node replay: actual intercell half-turn geometry, SU(2) clovers, Gaussian Clifford lift.
const p=1000003, mod=x=>((x%p)+p)%p, eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
let n=0;const chk=(a,b,msg)=>{if(!eq(a,b))throw Error(msg+': '+JSON.stringify([a,b]));n++;};
const q1=[1,0,0,0],qc=([w,x,y,z])=>[w,mod(-x),mod(-y),mod(-z)];
function qm([w,x,y,z],[a,b,c,d]){
 return [w*a-x*b-y*c-z*d,w*b+x*a+y*d-z*c,w*c-x*d+y*a+z*b,w*d+x*c-y*b+z*a].map(mod);
}
function inv(x){let b=mod(x), y=1,k=p-2;while(k){if(k%2)y=mod(y*b);b=mod(b*b);k=Math.floor(k/2);}return y;}
const unit=(x,y,z)=>{const u=x*x+y*y+z*z;return [1-u,2*x,2*y,2*z].map(v=>mod(v*inv(1+u)));};
const color=([w,x,y,z])=>[w,mod(-x),mod(-y),z];
const r=([w,x,y,z])=>[w,x,y,mod(-z)];
const gen=[0,1,2,3];
for(const b of [3,9,27])for(const k of [1,2,4]){
 const L=b*k;if(L<6)continue;
 const mx=x=>((x%L)+L)%L,mT=x=>((x%12)+12)%12;
 const site=(x,f)=>x.map((v,j)=>j===3?mT(f(v,j)):mx(f(v,j)));
 const step=(x,j,d)=>site(x,(v,l)=>v+(l===j?d:0));
 const th=x=>site(x,(v,j)=>j===1?2*b-1-v:j===2?b-1-v:v);
 for(let x=0;x<L;x++)for(let y=0;y<L;y++){
   const pt=[0,x,y,7],t=th(pt);
   chk(th(t),pt,"half-turn involution");
   chk(Math.floor(t[1]/b),mx(b*(1-Math.floor(x/b)))/b,"reflected direction-2 cell");
   chk(Math.floor(t[2]/b),mx(-b*Math.floor(y/b))/b,"reflected direction-3 cell");
 }
 const mid=(b-1)/2;
 const a=[0,b-1,mid,1],bb=[2,b-1,mid,5],m=[4,b-1,mid,9];
 for(const x of [a,bb,m]){
  chk(th(x),step(x,1,1),"selected bond reversal");
  chk(th(step(x,1,1)),x,"selected bond reverse endpoint");
  chk(Math.floor(x[1]/b)===Math.floor(step(x,1,1)[1]/b),k===1,"one-cell wrap vs distinct cells");
 }
 const Q=[unit(1,0,0),unit(0,1,0),unit(1,2,3)];
 for(const q of Q){chk(qm(q,qc(q)),q1,"SU(2) unit");chk(color(qc(q)),r(q),"half-turn plus color");}
 const changed=[a,bb,m];
 function get(x,j,qs){const i=changed.findIndex(y=>eq(x,y));return j===1&&i>=0?qs[i]:q1;}
 function path(x,ds,qs){
   let q=q1;
   for(const [j,d] of ds){
     const y=step(x,j,d);
     q=qm(q,d===1?get(x,j,qs):qc(get(y,j,qs)));
     x=y;
   }
   return q;
 }
 function cl(x,j,k,qs){
   const G=[[j,1],[k,1],[j,-1],[k,-1]];
   let s=[0,0,0];
   for(let l=0;l<4;l++){
     const q=path(x,[...G.slice(l),...G.slice(0,l)],qs);
     s=s.map((v,i)=>mod(v+q[i+1]));
   }
   return s;
 }
 const Qt=Q.map(qc);
 for(const x of changed)for(const dir of [0,1,2,3])for(const delta of [-1,0,1]){
   const y=step(x,dir,delta);
   for(const j of [1,2]){
     chk(cl(th(y),0,j,Qt),cl(y,0,j,Q).map(x=>mod(-x)),"actual signed clover covariance");
   }
   for(const j of gen)for(const k of gen)if(j!==k){
     const Pa=[[j,1],[k,1],[j,-1],[k,-1]];
     const tq=path(th(y),Pa.map(([l,d])=>[l,l===1||l===2?-d:d]),Qt);
     chk(tq,path(y,Pa,Q),"directed plaquette");
   }
 }
}
// Exact 4x4 Gaussian-integer gamma algebra.
const add=([a,b],[c,d])=>[a+c||0,b+d||0],mul=([a,b],[c,d])=>[a*c-b*d||0,a*d+b*c||0];
const msc=(x,z)=>x.map(row=>row.map(v=>mul(v,z)));
const mm=(x,y)=>x.map(row=>y[0].map((_,i)=>row.reduce((s,v,k)=>add(s,mul(v,y[k][i])),[0,0])));
const mt=x=>x[0].map((_,i)=>x.map(row=>row[i]));
const kr=(x,y)=>x.flatMap(ar=>y.map(br=>ar.flatMap(a=>br.map(b=>mul(a,b)))));
const I=[1,0],J=[0,1],Z=[0,0],NI=[-1,0],NJ=[0,-1];
const id=[[I,Z],[Z,I]],s1=[[Z,I],[I,Z]],s2=[[Z,NJ],[J,Z]],s3=[[I,Z],[Z,NI]],e=kr(id,id);
const g=[kr(s1,id),kr(s2,id),kr(s3,s1),kr(s3,s2)];
const B=mm(g[2],g[3]), Bi=msc(B,NI), C=mm(g[0],g[2]);
for(let j=0;j<4;j++){
  chk(mm(g[j],g[j]),e,"gamma square");
  chk(mm(mt(g[j]),C),msc(mm(C,g[j]),NI),"charge relation");
  chk(mm(mm(B,g[j]),Bi),msc(g[j],j>=2?NI:I),"Wilson spin half-turn");
  for(let k=j+1;k<4;k++)chk(mm(g[j],g[k]),msc(mm(g[k],g[j]),NI),"Clifford");
}
chk(mm(mm(mt(B),C),B),C,"Majorana congruence");
chk(mm(B,B),msc(e,NI),"spin lift square");
const v=[[I],[Z],[J],[Z]], vv=[[Z],[Z],[Z],[Z]];
chk(mm(g[2],v).map((row,k)=>[add(row[0],mul(J,mm(g[3],v)[k][0]))]),vv,"selected kernel");
chk(mm(B,v),msc(v,J),"phase on grade");
console.log(n+' exact intercell/orientation/clover/Clifford checks passed.');
