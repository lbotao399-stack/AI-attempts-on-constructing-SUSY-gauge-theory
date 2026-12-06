// Independent small exact replay of threshold overlap and optimal same-exterior coupling.
let checks=0;const ck=x=>{if(!x)throw Error('Failed at '+checks);checks++};
function lists(n,min=0){if(n===0)return [[]];const r=[];for(let v=min;v<=5;v++)for(const a of lists(n-1,v))r.push([v,...a]);return r}
function opt(a,b){const memo=new Map();
function f(i,k){if(i===a.length)return 0;const key=i+':'+k;if(memo.has(key))return memo.get(key);
let r=f(i+1,k);for(let j=0;j<b.length;j++)if((k&(1<<j))===0)r=Math.max(r,Math.min(a[i],b[j])+f(i+1,k|(1<<j)));memo.set(key,r);return r}
return f(0,0)}
for(let n=0;n<=4;n++)for(let m=0;m<=4;m++)for(const a of lists(n))for(const b of lists(m)){
let matched=0,signed=0,unpaired=0;
for(let t=0;t<5;t++){const x=a.filter(v=>v>t).length,y=b.filter(v=>v>t).length;matched+=Math.min(x,y);signed+=x-y;unpaired+=Math.abs(x-y)}
const quant=a.slice().reverse().slice(0,m).reduce((r,v,i)=>r+Math.min(v,b[b.length-1-i]),0);
const sum=a=>a.reduce((s,v)=>s+v,0);
ck(opt(a,b)===matched);ck(quant===matched);ck(sum(a)+sum(b)===2*matched+unpaired);
ck(sum(a)-sum(b)===signed);ck(Math.abs(signed)<=unpaired);
}
console.log(checks+' exact integer checks passed');
