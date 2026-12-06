// Replays exact superlevel capacities and shifted-bin inequalities for discrete mass packets.
let checks=0; const ck=(ok)=>{if(!ok) throw Error("exact check "+checks); checks++;};
const amp=(a,b)=>Math.min(a.y,-b.y);
const f=(A,B,allowed)=>{
 const F=(i,mask)=>i===A.length?0:Math.max(F(i+1,mask),...B.map((b,j)=>(mask>>j&1)||!allowed(A[i],b)?-1:amp(A[i],b)+F(i+1,mask|(1<<j))));
 return F(0,0);
};
const cap=(A,B)=>{
 let r=0;
 for(let u=0;u<8;u++)r+=Math.min(A.filter(a=>a.y>u).length,B.filter(b=>b.y< -u).length);
 return r;
};
for(let s=0;s<512;s++){
 const A=[],B=[];
 for(let i=0;i<6;i++){
  const y=((s*(i+7)+s*s*(i+2)+i*i*11+((s>>(i%6))&1)*17)%17)-8;
  const p={x:(i*7+(s>>(i%4)))%23,y};
  if(y>0)A.push(p);if(y<0)B.push(p);
 }
 ck(cap(A,B)===f(A,B,()=>true));
 for(let h=1;h<12;h++){
  const mh=f(A,B,(a,b)=>Math.abs(a.x-b.x)<=h);
  const mh2=f(A,B,(a,b)=>2*Math.abs(a.x-b.x)<=h);
  let bb=0;
  for(let j=0;j<h;j++){
   const q=o=>Math.floor((2*(o.x-j)-1)/(2*h));
   const qset=new Set([...A,...B].map(q));
   let single=0;
   for(const b of qset)single+=cap(A.filter(x=>q(x)===b),B.filter(x=>q(x)===b));
   ck(single===f(A,B,(a,b)=>q(a)===q(b)));
   bb+=single;
  }
  ck(bb<=h*mh);ck(2*bb>=h*mh2);
  for(const a of A)for(const b of B){
   let same=0;
   for(let j=0;j<h;j++)if(Math.floor((2*(a.x-j)-1)/(2*h))===Math.floor((2*(b.x-j)-1)/(2*h)))same++;
   ck(same===Math.max(0,h-Math.abs(a.x-b.x)));
  }
 }
}
console.log(checks+" exact checks");
