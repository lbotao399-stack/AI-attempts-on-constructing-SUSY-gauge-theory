// Run with Node or as V8 JS. No dependencies.
function run() {
  let graph=0,paths=0,polar=0,constants=0;
  const ck=(ok,which)=>{if(!ok)throw Error(which);};
  const id=[0,1,2], perms=[id,[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const m=(a,b)=>a.map((_,i)=>a[b[i]]), inv=a=>a.map((_,i)=>a.indexOf(i));
  const eq=(a,b)=>a.every((x,i)=>x===b[i]);
  const xs=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3));
  const site=x=>x.reduce((s,x,j)=>s+x*3**j,0);
  const path=x=>x.flatMap((n,j)=>Array(n).fill(j));
  for(let f=1;f<=5;f++){
    const u=(x,j)=>perms[((site(x)+1)*(j+5)*f + (site(x)**2 + 3*j*j + 4*f*f)*(site(x)+j+3*f))%6];
    const P=(word,z=[0,0,0,0])=>{let x=[...z],a=id;for(const j of word){a=m(a,u(x,j));x[j]++;}return {x,a};};
    for(const x of xs)for(let j=0;j<4;j++){
      if(x[j]===2)continue;
      const w=[...path(x),j],y=[...x];y[j]++;
      let n=0,i=w.length-1;
      const initial=P(w).a, last=P(path(y)).a; let factors=id;
      while(i>0 && w[i-1]>j){
        const p=P(w.slice(0,i-1)),a=P([w[i-1],j],p.x).a,b=P([j,w[i-1]],p.x).a;
        const fac=m(m(p.a,m(a,inv(b))),inv(p.a)); 
        const bef=P(w).a;[w[i-1],w[i]]=[w[i],w[i-1]];const aft=P(w).a;
        ck(eq(bef,m(fac,aft)),"plaquette telescoping step");paths++; 
        factors=m(factors,fac);i--;n++;
      }
      ck(n===x.slice(j+1).reduce((a,b)=>a+b,0)&&n<=2*(3-j)&&eq(w,path(y))&&eq(initial,m(factors,last)),"full path");
      paths++;
    }
  }
  const ev=[[1,1,1],[1,0,-1],[1,-2,1]],la=[0,1,3], dot=(a,b)=>a.reduce((p,x,i)=>p+x*b[i],0);
  const basis=xs.map(f=>xs.map(x=>x.reduce((s,xx,j)=>s*ev[f[j]][xx],1)));
  basis.forEach((v,i)=>{
    for(let j=0;j<basis.length;j++){ck((i===j?dot(v,basis[j])>0:dot(v,basis[j])===0),"orthogonal");graph++;}
    xs.forEach((x,k)=>{
      let L=0;
      for(let j=0;j<4;j++)for(const h of [-1,1])if(x[j]+h>=0&&x[j]+h<3)L+=v[k]-v[k+h*3**j];
      const lam=xs[i].reduce((s,u)=>s+la[u],0);
      ck(L===lam*v[k]&&(i===0?lam===0:lam>=1),"tensor Laplacian");graph++;
    });
  });
  // V=[[3,-4],[4,3]]/5. Set S positive symmetric not commuting with V.
  // Work with numerators V5,D10 and A5; D10=5I+V5.
  const mm=(a,b)=>a.map(r=>b[0].map((_,i)=>dot(r,b.map(x=>x[i]))));
  const tr=a=>a[0].map((_,i)=>a.map(x=>x[i]));
  const add=(a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j]));
  const twice=a=>a.map(r=>r.map(x=>2*x));
  const mot=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  for(const V of [[[3,-4],[4,3]],[[3,4],[-4,3]],[[-3,-4],[4,-3]],[[-3,4],[-4,-3]]])for(const S of [[[2,1],[1,3]],[[5,-2],[-2,3]],[[11,1],[1,1]]]){
    const D=add([[5,0],[0,5]],V), A=mm(V,S);
    ck(mot(mm(tr(V),V),[[25,0],[0,25]]),"polar unitarity");polar++;
    ck(mot(mm(tr(D),D),add(D,tr(D)).map(r=>r.map(x=>5*x))),"GW real identity");polar++;
    ck(mot(add(twice(A),twice(S).map(r=>r.map(x=>5*x))),twice(mm(D,S))),"polar factor with correct scale");polar++;
    ck(!mot(mm(V,S),mm(S,V)),"noncommuting fixture");polar++;
  }
  for(const x of [81===9*9,81*81===243*27,56*64<60*60,15*36>23*23,2*7*7<10*10,25*10>3*72,17*600>9360,600*600===360000,16<360000,255*64>127*127,12321*8>3*32768,2*707*707<1000000,41*171>7000,171*171===29241,256<29241]){
    ck(x,"rational constant");constants++;
  }
  return {graph,paths,polar,constants,total:graph+paths+polar+constants};
}
if(typeof console!=="undefined") console.log(run());

