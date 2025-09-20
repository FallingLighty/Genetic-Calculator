import tkinter as tk
from tkinter import ttk, messagebox, simpledialog, scrolledtext
import itertools
from collections import defaultdict
import sys
import re
import math
import numpy as np  # 添加numpy用于更精确的计算

def gcd(a, b):
    while b:
        a, b = b, a % b
    return a

def simplify_ratio(counts):
    non_zero_counts = [c for c in counts if c > 0]
    if not non_zero_counts:
        return "0:0"
    
    divisor = non_zero_counts[0]
    for c in non_zero_counts[1:]:
        divisor = gcd(divisor, c)
    
    simplified = [str(c // divisor) for c in counts]
    return ":".join(simplified)

class GeneConfig:
    def __init__(self, gene_id, chromosome, symbol=None):
        self.gene_id = gene_id
        self.chromosome = chromosome
        self.symbol = symbol or f"Gene{gene_id}"
        self.dominant_allele = self.symbol.upper()
        self.recessive_allele = self.symbol.lower()
        self.homozygous_lethal = False
        self.lethality_type = None
        self.lethality_rate = 1.0
        # 添加显性类型属性
        self.dominance_type = 'complete'  # 默认完全显性: 'complete', 'incomplete', 'codominant'
        
    def __repr__(self):
        return f"{self.symbol}: {self.chromosome}"

class GeneticCalculator:
    def __init__(self, debug=False):
        self.genes = []
        self.linkage_groups = []
        self.recombination_rates = {}
        self.debug = debug
    
    def add_gene(self, chromosome, symbol=None):
        gene_id = len(self.genes) + 1
        gene = GeneConfig(gene_id, chromosome, symbol)
        self.genes.append(gene)
        return gene
    
    def set_linkage(self, gene1_id, gene2_id, recombination_rate=0.5):
        if gene1_id < 1 or gene1_id > len(self.genes) or gene2_id < 1 or gene2_id > len(self.genes):
            raise ValueError("无效的基因ID")
        
        linkage_pair = tuple(sorted((gene1_id, gene2_id)))
        if linkage_pair not in self.linkage_groups:
            self.linkage_groups.append(linkage_pair)
        
        self.recombination_rates[linkage_pair] = recombination_rate
    
    def are_genes_linked(self, gene1_id, gene2_id):
        pair = tuple(sorted((gene1_id, gene2_id)))
        return pair in self.linkage_groups
    
    def get_recombination_rate(self, gene1_id, gene2_id):
        pair = tuple(sorted((gene1_id, gene2_id)))
        return self.recombination_rates.get(pair, 0.5)
    
    def generate_gametes_for_gene(self, genotype, gene_config, is_male=False):
        if not genotype:
            return []
            
        if gene_config.chromosome == 'x_linked' and is_male:
            # 处理男性X染色体基因
            if ' ' in genotype:
                # 处理"XA Y"格式
                return genotype.split()
            elif 'Y' in genotype:
                # 处理"XAY"格式
                x_part = genotype[:genotype.index('Y')]
                return [x_part, 'Y']
            else:
                # 处理单基因格式
                return [genotype, 'Y']
        
        if gene_config.chromosome == 'x_linked' and not is_male:
            # 处理女性X染色体基因
            if ' ' in genotype:
                # 处理"XA Xa"格式
                return genotype.split()
            elif len(genotype) % 2 == 0:
                # 处理"XAXa"格式
                return [genotype[i:i+2] for i in range(0, len(genotype), 2)]
            else:
                return [genotype]
        
        # 常染色体处理
        alleles = list(genotype)
        if len(alleles) == 1:
            return [alleles[0]]
        
        if len(set(alleles)) == 1:
            return [alleles[0]]
        else:
            return [alleles[0], alleles[1]]
    
    def determine_phenotype_for_gene(self, genotype, gene_config, sex=None):
        if not genotype:
            return "未知"
        
        # 提取等位基因部分
        alleles = []
        if gene_config.chromosome == 'x_linked':
            # 从基因型中提取等位基因
            for i, char in enumerate(genotype):
                if char == 'X' and i+1 < len(genotype):
                    alleles.append(genotype[i+1])
            # 处理包含空格的基因型
            if not alleles and ' ' in genotype:
                for part in genotype.split():
                    if part.startswith('X') and len(part) > 1:
                        alleles.append(part[1])
        else:
            # 常染色体基因 - 直接取等位基因
            alleles = [a for a in genotype if a in (gene_config.dominant_allele, gene_config.recessive_allele)]
        
        # 检查致死条件
        if gene_config.lethality_type == 'dominant':
            # 显性纯合致死：AA
            if gene_config.dominant_allele in alleles and all(a == gene_config.dominant_allele for a in alleles):
                return "致死"
        elif gene_config.lethality_type == 'recessive':
            # 隐性纯合致死：aa
            if all(a == gene_config.recessive_allele for a in alleles):
                return "致死"
        
        # 处理X染色体基因
        if gene_config.chromosome == 'x_linked':
            if sex == 'male' or 'Y' in genotype:
                # 男性只有一条X染色体
                if alleles and gene_config.dominant_allele in alleles:
                    return "显性"
                else:
                    return "隐性"
            
            # 女性性染色体
            if gene_config.dominant_allele in alleles:
                return "显性"
            return "隐性"
        
        # 常染色体处理 - 根据显性类型处理
        dominant_present = gene_config.dominant_allele in alleles
        recessive_present = gene_config.recessive_allele in alleles
        
        # 根据显性类型确定表型
        if gene_config.dominance_type == 'complete':  # 完全显性
            if dominant_present:
                return "显性"
            else:
                return "隐性"
        elif gene_config.dominance_type == 'incomplete':  # 不完全显性
            if all(a == gene_config.dominant_allele for a in alleles):
                return "显性"
            elif all(a == gene_config.recessive_allele for a in alleles):
                return "隐性"
            else:  # 杂合子
                return "中间型"
        elif gene_config.dominance_type == 'codominant':  # 共显性
            if all(a == gene_config.dominant_allele for a in alleles):
                return "显性"
            elif all(a == gene_config.recessive_allele for a in alleles):
                return "隐性"
            else:  # 杂合子
                return "共显性"
        else:  # 默认完全显性
            if dominant_present:
                return "显性"
            return "隐性"
    
    def determine_sex(self, genotype):
        if ' ' in genotype:
            parts = genotype.split()
            for part in parts:
                if 'Y' in part:
                    return 'male'
                if part.startswith('X') and len(part) > 1:
                    return 'female'
            return 'female'
        
        if 'Y' in genotype:
            return 'male'
        
        # 统计X染色体数量
        x_count = genotype.count('X')
        if x_count == 1:
            return 'male'
        return 'female'
    
    def generate_gametes(self, parent_genotypes, is_male=False):
        if self.debug:
            print(f"\n[DEBUG] 生成配子: parent_genotypes={parent_genotypes}, is_male={is_male}")
        
        gene_genotypes = {}
        for gene in self.genes:
            gene_genotypes[gene.gene_id] = parent_genotypes.get(gene.gene_id, "")
        
        if self.debug:
            print(f"[DEBUG] 基因型配置: {gene_genotypes}")
        
        linked_groups = {}
        unlinked_genes = set(gene.gene_id for gene in self.genes)
        
        for gene1_id, gene2_id in self.linkage_groups:
            group_found = False
            for group in linked_groups.values():
                if gene1_id in group or gene2_id in group:
                    group.add(gene1_id)
                    group.add(gene2_id)
                    group_found = True
                    break
            
            if not group_found:
                group_id = len(linked_groups) + 1
                linked_groups[group_id] = {gene1_id, gene2_id}
            
            unlinked_genes.discard(gene1_id)
            unlinked_genes.discard(gene2_id)
        
        for gene_id in unlinked_genes:
            group_id = len(linked_groups) + 1
            linked_groups[group_id] = {gene_id}
        
        if self.debug:
            print(f"[DEBUG] 连锁分组: {linked_groups}")
            print(f"[DEBUG] 未连锁基因: {unlinked_genes}")
        
        group_gametes = []
        for group_id, genes in linked_groups.items():
            alleles_per_gene = {}
            for gene_id in genes:
                gene_config = self.genes[gene_id - 1]
                alleles = self.generate_gametes_for_gene(
                    gene_genotypes[gene_id], gene_config, is_male
                )
                alleles_per_gene[gene_id] = alleles
            
            if self.debug:
                print(f"[DEBUG] 基因 {gene_id} 的配子: {alleles}")
            
            if len(genes) == 1:
                group_gametes.append(alleles_per_gene[list(genes)[0]])
                continue
            
            gene_ids = sorted(genes)
            
            parental_chromosomes = []
            for i in range(2):
                chromosome = []
                for gene_id in gene_ids:
                    genotype = gene_genotypes[gene_id]
                    if len(genotype) > i:
                        chromosome.append(genotype[i])
                    elif genotype:
                        chromosome.append(genotype[0])
                    else:
                        chromosome.append('')
                parental_chromosomes.append(tuple(chromosome))
            
            recombination_rate = self.get_recombination_rate(gene_ids[0], gene_ids[1])
            non_recombinant_rate = 1 - recombination_rate
            
            gametes = []
            
            # 处理完全连锁情况
            if recombination_rate == 0:
                # 只添加亲本型配子
                gametes.append(''.join(parental_chromosomes[0]))
                gametes.append(''.join(parental_chromosomes[1]))
            else:
                # 添加非重组配子（按比例）
                num_non_recombinant = int(100 * (1 - recombination_rate))
                for _ in range(num_non_recombinant):
                    gametes.append(''.join(parental_chromosomes[0]))
                    gametes.append(''.join(parental_chromosomes[1]))
                
                # 添加重组配子（按比例）
                if len(parental_chromosomes[0]) >= 2 and len(parental_chromosomes[1]) >= 2:
                    recombinant_chrom1 = (parental_chromosomes[0][0], parental_chromosomes[1][1])
                    recombinant_chrom2 = (parental_chromosomes[1][0], parental_chromosomes[0][1])
                    
                    num_recombinant = int(100 * recombination_rate)
                    for _ in range(num_recombinant):
                        gametes.append(''.join(recombinant_chrom1))
                        gametes.append(''.join(recombinant_chrom2))
            
            group_gametes.append(gametes)
        
        if self.debug:
            print(f"[DEBUG] 组配子: {group_gametes}")
        
        all_possible_gametes = []
        for gamete_combination in itertools.product(*group_gametes):
            full_gamete = ''.join(gamete_combination)
            all_possible_gametes.append(full_gamete)
        
        if self.debug:
            print(f"[DEBUG] 所有可能配子: {all_possible_gametes}")
        
        return all_possible_gametes
    
    def combine_genotypes(self, gamete1, gamete2):
        # 对于混合基因型（常染色体+性染色体），分别处理
        if any(gene.chromosome == 'x_linked' for gene in self.genes) and any(gene.chromosome == 'autosomal' for gene in self.genes):
            # 分离常染色体和性染色体等位基因
            auto_alleles = []
            sex_alleles = []
            
            # 处理亲本1
            for gene in self.genes:
                if gene.chromosome == 'autosomal':
                    # 常染色体取首字符
                    if gamete1:
                        auto_alleles.append(gamete1[0])
                        gamete1 = gamete1[1:]
                else:  # x_linked
                    # 性染色体取剩余部分
                    sex_alleles.append(gamete1)
                    gamete1 = ""
            
            # 处理亲本2
            for gene in self.genes:
                if gene.chromosome == 'autosomal':
                    if gamete2:
                        auto_alleles.append(gamete2[0])
                        gamete2 = gamete2[1:]
                else:  # x_linked
                    sex_alleles.append(gamete2)
                    gamete2 = ""
            
            # 排序常染色体等位基因（显性在前）
            auto_alleles_sorted = sorted(auto_alleles, key=lambda x: (x.islower(), x))
            autosomal_genotype = ''.join(auto_alleles_sorted)
            sex_linked_genotype = " ".join(sex_alleles)
            
            return autosomal_genotype + " " + sex_linked_genotype
        
        # 对于性染色体基因，直接组合
        if any(gene.chromosome == 'x_linked' for gene in self.genes):
            return gamete1 + " " + gamete2
        
        # 常染色体基因组合
        alleles1 = list(gamete1)
        alleles2 = list(gamete2)
        
        combined = []
        for i in range(len(alleles1)):
            gene_alleles = sorted([alleles1[i], alleles2[i]], key=lambda x: (x.islower(), x))
            combined.append(''.join(gene_alleles))
        
        return ''.join(combined)
    
    def is_lethal_genotype(self, genotype, gene):
        if not gene.homozygous_lethal:
            return False
        
        # 提取该基因的等位基因部分
        alleles = []
        if gene.chromosome == 'x_linked':
            # 性染色体基因 - 查找X染色体上的等位基因
            if ' ' in genotype:
                parts = genotype.split()
                for part in parts:
                    if part.startswith('X') and len(part) > 1:
                        alleles.append(part[1])
            else:
                for i, char in enumerate(genotype):
                    if char == 'X' and i+1 < len(genotype):
                        alleles.append(genotype[i+1])
        else:
            # 常染色体基因 - 直接取等位基因
            if ' ' in genotype:
                # 混合基因型，常染色体部分是第一个单词
                autosomal_part = genotype.split()[0]
                alleles = [a for a in autosomal_part if a in (gene.dominant_allele, gene.recessive_allele)]
            else:
                alleles = [a for a in genotype if a in (gene.dominant_allele, gene.recessive_allele)]
        
        # 检查致死条件
        if gene.lethality_type == 'dominant':
            # 显性纯合致死：AA
            if gene.dominant_allele in alleles and all(a == gene.dominant_allele for a in alleles):
                return True
        elif gene.lethality_type == 'recessive':
            # 隐性纯合致死：aa
            if all(a == gene.recessive_allele for a in alleles):
                return True
        
        return False
    
    def format_genotype_with_sex(self, genotype):
        """格式化基因型，包括性染色体和性别标注"""
        # 对于混合基因型（常染色体+性染色体），特殊处理
        if ' ' in genotype and any(g.chromosome == 'x_linked' for g in self.genes):
            parts = genotype.split()
            autosomal_part = parts[0]
            sex_parts = parts[1:]
            
            # 确定性别
            sex = self.determine_sex(genotype)
            
            # 格式化性染色体部分 - 确保显性基因在前，Y染色体在后
            formatted_sex = []
            x_alleles = []
            y_present = False
            
            # 分离X等位基因和Y染色体
            for part in sex_parts:
                if part.startswith('X') and len(part) > 1:
                    # 提取等位基因
                    allele = part[1]
                    # 如果是显性基因（大写），优先排序
                    if allele.isupper():
                        x_alleles.insert(0, f"X^{allele}")
                    else:
                        x_alleles.append(f"X^{allele}")
                elif part == 'Y':
                    y_present = True
            
            # 对于女性，排序X等位基因：显性在前，隐性在后
            if sex == 'female' and len(x_alleles) > 1:
                # 确保显性基因在前
                if x_alleles[1].endswith('^' + self.genes[1].dominant_allele):
                    x_alleles[0], x_alleles[1] = x_alleles[1], x_alleles[0]
            
            # 组合性染色体部分
            formatted_sex = x_alleles
            if y_present:
                formatted_sex.append("Y")
            
            return f"{autosomal_part} {' '.join(formatted_sex)} ({sex})"
        
        # 原有处理逻辑
        sex = self.determine_sex(genotype)
        formatted_parts = []
        
        # 处理性染色体基因
        for gene in self.genes:
            if gene.chromosome == 'x_linked':
                alleles = []
                if ' ' in genotype:
                    parts = genotype.split()
                    for part in parts:
                        if part.startswith('X') and len(part) > 1:
                            alleles.append(part[1])
                else:
                    for i, char in enumerate(genotype):
                        if char == 'X' and i+1 < len(genotype):
                            alleles.append(genotype[i+1])
                
                # 确保显性基因在前
                if len(alleles) > 1 and alleles[1].isupper():
                    alleles[0], alleles[1] = alleles[1], alleles[0]
                
                if sex == 'male':
                    if alleles:
                        formatted_parts.append(f"X^{alleles[0]} Y")
                    else:
                        formatted_parts.append("Y")
                else:
                    if len(alleles) >= 2:
                        formatted_parts.append(f"X^{alleles[0]} X^{alleles[1]}")
                    elif alleles:
                        formatted_parts.append(f"X^{alleles[0]}")
                break  # 只处理一个X连锁基因
        
        # 处理常染色体基因
        start_index = 0
        for gene in self.genes:
            if gene.chromosome != 'x_linked':
                if start_index + 2 <= len(genotype):
                    allele1 = genotype[start_index]
                    allele2 = genotype[start_index+1]
                    # 确保显性基因在前
                    if allele2.isupper():
                        allele1, allele2 = allele2, allele1
                    formatted_parts.append(f"{allele1}{allele2}")
                    start_index += 2
                elif start_index < len(genotype):
                    formatted_parts.append(genotype[start_index])
                    start_index += 1
        
        return " ".join(formatted_parts) + f" ({sex})"
    
    def validate_mixed_inheritance(self, offspring_genotypes):
        """验证混合基因型处理是否正确"""
        print("\n[DEBUG] === 混合基因型验证 ===")
        for i, genotype in enumerate(offspring_genotypes):
            if ' ' in genotype:  # 仅检查组合型基因型
                parts = genotype.split()
                # 检查常染色体部分格式
                if len(parts) < 2:
                    print(f"错误! 基因型格式错误: {genotype}")
                    continue
                
                autosomal_part = parts[0]
                sex_parts = parts[1:]
                
                # 检查常染色体格式
                if len(autosomal_part) != 2 or not autosomal_part.isalpha():
                    print(f"警告! 常染色体格式可能错误: {genotype}")
                
                # 检查性染色体格式
                if any('Y' in part for part in sex_parts):  # 男性
                    if len(sex_parts) != 2:
                        print(f"警告! 性染色体(男)格式可能错误: {genotype}")
                else:  # 女性
                    if len(sex_parts) != 2:
                        print(f"警告! 性染色体(女)格式可能错误: {genotype}")
                
                print(f"[DEBUG] 子代{i+1}: 格式正确 - {genotype}")
    
    def determine_phenotype(self, offspring_genotype):
        phenotype_parts = []
        sex = self.determine_sex(offspring_genotype)
        
        # 处理混合基因型（常染色体+性染色体）
        if ' ' in offspring_genotype:
            parts = offspring_genotype.split()
            autosomal_part = parts[0]
            sex_parts = parts[1:]
            
            # 处理常染色体基因
            start_index = 0
            for gene in self.genes:
                if gene.chromosome == 'autosomal':
                    if start_index + 2 <= len(autosomal_part):
                        gene_genotype = autosomal_part[start_index:start_index+2]
                        phenotype = self.determine_phenotype_for_gene(gene_genotype, gene, sex)
                        phenotype_parts.append(f"{gene.symbol}:{phenotype}")
                        start_index += 2
            
            # 处理性染色体基因
            for gene in self.genes:
                if gene.chromosome == 'x_linked':
                    alleles = []
                    for part in sex_parts:
                        if part.startswith('X') and len(part) > 1:
                            alleles.append(part[1])
                    if alleles:
                        phenotype = self.determine_phenotype_for_gene(''.join(alleles), gene, sex)
                        phenotype_parts.append(f"{gene.symbol}:{phenotype}")
                    break
        else:
            # 原有处理逻辑
            # 处理性染色体基因
            for gene in self.genes:
                if gene.chromosome == 'x_linked':
                    alleles = []
                    for i, char in enumerate(offspring_genotype):
                        if char == 'X' and i+1 < len(offspring_genotype):
                            alleles.append(offspring_genotype[i+1])
                    
                    if alleles:
                        phenotype = self.determine_phenotype_for_gene(''.join(alleles), gene, sex)
                        phenotype_parts.append(f"{gene.symbol}:{phenotype}")
                    break
            
            # 处理常染色体基因
            start_index = 0
            for gene in self.genes:
                if gene.chromosome != 'x_linked':
                    if start_index + 2 <= len(offspring_genotype):
                        gene_genotype = offspring_genotype[start_index:start_index+2]
                        phenotype = self.determine_phenotype_for_gene(gene_genotype, gene, sex)
                        phenotype_parts.append(f"{gene.symbol}:{phenotype}")
                        start_index += 2
                    elif start_index < len(offspring_genotype):
                        gene_genotype = offspring_genotype[start_index]
                        phenotype = self.determine_phenotype_for_gene(gene_genotype, gene, sex)
                        phenotype_parts.append(f"{gene.symbol}:{phenotype}")
                        start_index += 1
        
        return " | ".join(phenotype_parts)
    
    def calculate_genotype_ratio(self, offspring_genotypes):
        simplified_genotypes = []
        
        for geno in offspring_genotypes:
            formatted = self.format_genotype_with_sex(geno)
            # 移除性别标注部分
            if " (" in formatted:
                formatted = formatted.split(" (")[0]
            simplified_genotypes.append(formatted)
        
        genotype_counts = {}
        for genotype in simplified_genotypes:
            genotype_counts[genotype] = genotype_counts.get(genotype, 0) + 1
        
        unique_genotypes = sorted(genotype_counts.keys())
        counts = [genotype_counts[g] for g in unique_genotypes]
        ratio = simplify_ratio(counts)
        
        if self.debug:
            print(f"[DEBUG] 基因型统计: {genotype_counts}")
            print(f"[DEBUG] 简化基因型: {simplified_genotypes}")
        
        return ratio, unique_genotypes, counts
    
    def calculate_offspring_ratio(self, parent1_genotypes, parent2_genotypes, parent1_is_male=False, parent2_is_male=False):
        parent1_gametes = self.generate_gametes(parent1_genotypes, parent1_is_male)
        parent2_gametes = self.generate_gametes(parent2_genotypes, parent2_is_male)
        
        if self.debug:
            print(f"\n[DEBUG] 亲本1配子: {parent1_gametes}")
            print(f"[DEBUG] 亲本2配子: {parent2_gametes}")
            print(f"[DEBUG] 配子组合总数: {len(parent1_gametes)} × {len(parent2_gametes)} = {len(parent1_gametes)*len(parent2_gametes)}")
        
        offspring_counts = {}
        offspring_details = []
        offspring_genotypes = []
        
        total_possible = len(parent1_gametes) * len(parent2_gametes)
        lethal_count = 0
        
        for gamete1 in parent1_gametes:
            for gamete2 in parent2_gametes:
                # 组合基因型
                offspring_genotype = self.combine_genotypes(gamete1, gamete2)
                
                # 检查是否致死
                lethal = False
                for gene in self.genes:
                    if self.is_lethal_genotype(offspring_genotype, gene):
                        if self.debug:
                            print(f"[DEBUG] 致死基因型: {offspring_genotype} for gene {gene.symbol}")
                        lethal = True
                        lethal_count += 1
                        break
                
                if lethal:
                    continue
                
                # 确定表型
                phenotype = self.determine_phenotype(offspring_genotype)
                
                # 格式化基因型（带性染色体符号和性别）
                formatted_genotype = self.format_genotype_with_sex(offspring_genotype)
                
                offspring_counts[phenotype] = offspring_counts.get(phenotype, 0) + 1
                offspring_details.append({
                    'genotype': formatted_genotype,
                    'phenotype': phenotype
                })
                offspring_genotypes.append(offspring_genotype)
        
        if self.debug:
            print(f"[DEBUG] 子代基因型列表: {offspring_genotypes}")
            print(f"[DEBUG] 表型统计: {offspring_counts}")
            print(f"[DEBUG] 致死个体数: {lethal_count}/{total_possible}")
            # 验证混合基因型格式
            if any(' ' in geno for geno in offspring_genotypes):
                self.validate_mixed_inheritance(offspring_genotypes)
        
        # 计算表型比例
        phenotypes = sorted(offspring_counts.keys())
        counts = [offspring_counts[p] for p in phenotypes]
        phenotype_ratio = simplify_ratio(counts)
        
        # 计算基因型比例（用A_表示显性）
        genotype_ratio, unique_genotypes, genotype_counts = self.calculate_genotype_ratio(offspring_genotypes)
        
        return phenotypes, counts, phenotype_ratio, offspring_details, genotype_ratio, unique_genotypes, genotype_counts, lethal_count

class EpistasisCalculator:
    def __init__(self):
        self.phenotype_map = {}
        self.lethal_genotypes = set()
    
    def set_phenotype_mapping(self, mapping):
        self.phenotype_map = mapping
    
    def set_lethal_genotypes(self, lethal_genotypes):
        self.lethal_genotypes = set(geno.upper() for geno in lethal_genotypes)
    
    def get_phenotype(self, genotype):
        """根据基因型确定表型"""
        # 简化基因型表示 (A_B_格式)
        simplified = []
        
        # 第一个基因 - 处理显性基因
        if genotype[0] == 'A' or genotype[1] == 'A':
            simplified.append('A_')
        else:
            simplified.append('aa')
        
        # 第二个基因 - 处理显性基因
        if genotype[2] == 'B' or genotype[3] == 'B':
            simplified.append('B_')
        else:
            simplified.append('bb')
        
        simplified_geno = ''.join(simplified)
        
        # 查找表型
        for pattern, phenotype in self.phenotype_map.items():
            if pattern == simplified_geno:
                return phenotype
        
        return "未知"
    
    def generate_gametes(self, genotype):
        # 确保基因型长度是4个字符
        if len(genotype) != 4:
            raise ValueError(f"基因型长度应为4个字符，但得到: {genotype}")
        
        gene1 = genotype[:2]
        gene2 = genotype[2:]
        
        gametes1 = self._generate_gametes_for_gene(gene1)
        gametes2 = self._generate_gametes_for_gene(gene2)
        
        all_gametes = []
        for g1 in gametes1:
            for g2 in gametes2:
                all_gametes.append(g1 + g2)
        
        return all_gametes
    
    def _generate_gametes_for_gene(self, gene):
        if gene[0] == gene[1]:
            return [gene[0]]
        return [gene[0], gene[1]]
    
    def calculate_epistasis_ratio(self, parent1, parent2):
        # 确保基因型是4个字符
        if len(parent1) != 4 or len(parent2) != 4:
            raise ValueError("亲本基因型应为4个字符 (例如 'AaBb')")
        
        gametes1 = self.generate_gametes(parent1)
        gametes2 = self.generate_gametes(parent2)
        
        offspring_genotypes = []
        phenotypes = []
        lethal_count = 0
        
        for g1 in gametes1:
            for g2 in gametes2:
                # 组合基因型
                gene1 = ''.join(sorted([g1[0], g2[0]], key=lambda x: (x.isupper(), x)))
                gene2 = ''.join(sorted([g1[1], g2[1]], key=lambda x: (x.isupper(), x)))
                genotype = gene1 + gene2
                
                # 检查是否致死
                if genotype.upper() in self.lethal_genotypes:
                    lethal_count += 1
                    continue
                
                phenotype = self.get_phenotype(genotype)
                
                offspring_genotypes.append(genotype)
                phenotypes.append(phenotype)
        
        # 统计表型比例
        phenotype_counts = {}
        for p in phenotypes:
            phenotype_counts[p] = phenotype_counts.get(p, 0) + 1
        
        unique_phenotypes = sorted(phenotype_counts.keys())
        counts = [phenotype_counts[p] for p in unique_phenotypes]
        ratio = simplify_ratio(counts)
        
        return ratio, unique_phenotypes, counts, offspring_genotypes, phenotypes, lethal_count

class PopulationGeneticsCalculator:
    """群体遗传计算器 - 使用哈代-温伯格定律"""
    def __init__(self):
        self.allele_frequencies = {}
        self.genotype_frequencies = {}
        self.population_size = 0
        self.lethality_type = None  # 新增：致死类型，可以是 None, 'dominant', 'recessive'
        
    def set_lethality_type(self, lethality_type):
        """设置致死类型"""
        self.lethality_type = lethality_type
        
    def calculate_from_observed(self, observed_aa, observed_aa_hetero, observed_aa_homo):
        """从观察到的基因型数量计算等位基因频率"""
        total = observed_aa + observed_aa_hetero + observed_aa_homo
        if total == 0:
            return 0, 0, 0, 0, 0, 0
        
        # 根据致死类型调整计算
        if self.lethality_type == 'recessive':
            # 隐性纯合致死，aa个体不存活
            # 只考虑AA和Aa个体
            viable_total = observed_aa + observed_aa_hetero
            if viable_total == 0:
                return 0, 0, 0, 0, 0, 0
                
            p = (2 * observed_aa + observed_aa_hetero) / (2 * viable_total)
            q = 1 - p
            
            # 计算预期基因型频率（考虑致死）
            exp_aa = p * p * total
            exp_aa_hetero = 2 * p * q * total
            exp_aa_homo = 0  # aa个体致死，预期数量为0
            
            return p, q, exp_aa, exp_aa_hetero, exp_aa_homo, total
            
        elif self.lethality_type == 'dominant':
            # 显性纯合致死，AA个体不存活
            # 只考虑Aa和aa个体
            viable_total = observed_aa_hetero + observed_aa_homo
            if viable_total == 0:
                return 0, 0, 0, 0, 0, 0
                
            q = (2 * observed_aa_homo + observed_aa_hetero) / (2 * viable_total)
            p = 1 - q
            
            # 计算预期基因型频率（考虑致死）
            exp_aa = 0  # AA个体致死，预期数量为0
            exp_aa_hetero = 2 * p * q * total
            exp_aa_homo = q * q * total
            
            return p, q, exp_aa, exp_aa_hetero, exp_aa_homo, total
        
        else:
            # 无致死情况
            # 计算等位基因频率
            p = (2 * observed_aa + observed_aa_hetero) / (2 * total)  # 显性等位基因频率
            q = 1 - p  # 隐性等位基因频率
            
            # 计算预期基因型频率（哈代-温伯格平衡）
            exp_aa = p * p * total  # AA 预期数量
            exp_aa_hetero = 2 * p * q * total  # Aa 预期数量
            exp_aa_homo = q * q * total  # aa 预期数量
            
            return p, q, exp_aa, exp_aa_hetero, exp_aa_homo, total
    
    def calculate_from_allele_frequency(self, p, population_size):
        """从等位基因频率计算预期基因型频率"""
        q = 1 - p
        
        # 根据致死类型调整计算
        if self.lethality_type == 'recessive':
            # 隐性纯合致死，aa个体不存活
            # 重新计算等位基因频率（考虑致死）
            viable_total = population_size * (p*p + 2*p*q)  # 存活个体总数
            if viable_total == 0:
                return q, 0, 0, 0
                
            # 计算预期基因型频率（考虑致死）
            exp_aa = p * p * population_size
            exp_aa_hetero = 2 * p * q * population_size
            exp_aa_homo = 0  # aa个体致死，预期数量为0
            
            return q, exp_aa, exp_aa_hetero, exp_aa_homo
            
        elif self.lethality_type == 'dominant':
            # 显性纯合致死，AA个体不存活
            # 重新计算等位基因频率（考虑致死）
            viable_total = population_size * (2*p*q + q*q)  # 存活个体总数
            if viable_total == 0:
                return q, 0, 0, 0
                
            # 计算预期基因型频率（考虑致死）
            exp_aa = 0  # AA个体致死，预期数量为0
            exp_aa_hetero = 2 * p * q * population_size
            exp_aa_homo = q * q * population_size
            
            return q, exp_aa, exp_aa_hetero, exp_aa_homo
        
        else:
            # 无致死情况
            # 计算预期基因型频率（哈代-温伯格平衡）
            exp_aa = p * p * population_size  # AA 预期数量
            exp_aa_hetero = 2 * p * q * population_size  # Aa 预期数量
            exp_aa_homo = q * q * population_size  # aa 预期数量
            
            return q, exp_aa, exp_aa_hetero, exp_aa_homo
    
    def chi_square_test(self, observed_aa, observed_aa_hetero, observed_aa_homo, 
                       expected_aa, expected_aa_hetero, expected_aa_homo):
        """卡方检验 - 检验群体是否处于哈代-温伯格平衡"""
        # 计算卡方值
        chi2 = 0
        if expected_aa > 0:
            chi2 += (observed_aa - expected_aa) ** 2 / expected_aa
        if expected_aa_hetero > 0:
            chi2 += (observed_aa_hetero - expected_aa_hetero) ** 2 / expected_aa_hetero
        if expected_aa_homo > 0:
            chi2 += (observed_aa_homo - expected_aa_homo) ** 2 / expected_aa_homo
        
        # 自由度 = 基因型数 - 等位基因数 = 3 - 2 = 1
        # 显著性水平 0.05 对应的卡方值为 3.841
        return chi2, chi2 < 3.841
    
    def calculate_allele_frequency(self, observed_aa, observed_aa_hetero, observed_aa_homo):
        """计算单个基因的等位基因频率"""
        total = observed_aa + observed_aa_hetero + observed_aa_homo
        if total == 0:
            return 0, 0, 0, 0
        
        # 计算等位基因频率
        p = (2 * observed_aa + observed_aa_hetero) / (2 * total)  # 显性等位基因频率
        q = 1 - p  # 隐性等位基因频率
        
        # 计算等位基因数量
        A_count = 2 * observed_aa + observed_aa_hetero
        a_count = 2 * observed_aa_homo + observed_aa_hetero
        
        return p, q, A_count, a_count

    def calculate_from_recessive_trait_frequency(self, recessive_frequency, population_size):
        """从隐性性状频率计算等位基因频率和基因型频率"""
        # 验证输入
        if recessive_frequency < 0 or recessive_frequency > 1:
            raise ValueError("隐性性状频率必须在0到1之间")
        
        # 计算隐性等位基因频率 (q)
        q = math.sqrt(recessive_frequency)
        p = 1 - q
        
        # 计算预期基因型频率（哈代-温伯格平衡）
        exp_aa = p * p * population_size  # AA 预期数量
        exp_aa_hetero = 2 * p * q * population_size  # Aa 预期数量
        exp_aa_homo = q * q * population_size  # aa 预期数量
        
        return p, q, exp_aa, exp_aa_hetero, exp_aa_homo, population_size


class GeneticCalculatorApp:
    def __init__(self, root):
        self.root = root
        self.root.title("遗传学计算器")
        self.root.geometry("750x750")  # 增加窗口大小以容纳新选项
        self.root.configure(bg="#f0f8ff")
        
        # 设置样式
        self.style = ttk.Style()
        self.style.configure("TFrame", background="#f0f8ff")
        self.style.configure("TLabel", background="#f0f8ff", font=("Arial", 10))
        self.style.configure("TButton", font=("Arial", 10), padding=5)
        self.style.configure("TNotebook", background="#f0f8ff")
        self.style.configure("TNotebook.Tab", font=("Arial", 10, "bold"))
        self.style.configure("Title.TLabel", font=("Arial", 16, "bold"), foreground="#2c3e50")
        
        # 创建主框架
        self.main_frame = ttk.Frame(root)
        self.main_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # 标题
        title_label = ttk.Label(self.main_frame, text="遗传学计算器", style="Title.TLabel")
        title_label.pack(pady=10)
        
        # 创建选项卡
        self.notebook = ttk.Notebook(self.main_frame)
        self.notebook.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)
        
        # 标准计算器选项卡
        self.standard_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.standard_frame, text="标准遗传计算")
        
        # 基因互作计算器选项卡
        self.epistasis_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.epistasis_frame, text="基因互作计算")
        
        # 群体遗传计算选项卡
        self.population_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.population_frame, text="群体遗传计算")
        
        # 初始化三个计算器界面
        self.setup_standard_calculator()
        self.setup_epistasis_calculator()
        self.setup_population_calculator()
        
        self.status_var = tk.StringVar()
        self.status_var.set("本软件由B站UP主晖落然制作")
        status_bar = ttk.Label(root, textvariable=self.status_var, relief=tk.SUNKEN, anchor=tk.W)
        status_bar.pack(side=tk.BOTTOM, fill=tk.X)
    
    def setup_standard_calculator(self):
        # 创建滚动区域
        canvas = tk.Canvas(self.standard_frame)
        scrollbar = ttk.Scrollbar(self.standard_frame, orient="vertical", command=canvas.yview)
        self.scrollable_frame = ttk.Frame(canvas)
        
        self.scrollable_frame.bind(
            "<Configure>",
            lambda e: canvas.configure(scrollregion=canvas.bbox("all"))
        )
        
        canvas.create_window((0, 0), window=self.scrollable_frame, anchor="nw")
        canvas.configure(yscrollcommand=scrollbar.set)
        
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        
        # 基因配置部分
        config_frame = ttk.LabelFrame(self.scrollable_frame, text="基因配置")
        config_frame.pack(fill=tk.X, padx=10, pady=10)
        
        # 基因数量选择
        ttk.Label(config_frame, text="基因对数:").grid(row=0, column=0, padx=5, pady=5, sticky="w")
        self.gene_count_var = tk.StringVar()
        self.gene_count_var.set("1")
        gene_count_1 = ttk.Radiobutton(config_frame, text="1", variable=self.gene_count_var, value="1")
        gene_count_1.grid(row=0, column=1, padx=5, pady=5)
        gene_count_2 = ttk.Radiobutton(config_frame, text="2", variable=self.gene_count_var, value="2")
        gene_count_2.grid(row=0, column=2, padx=5, pady=5)
        
        # 基因配置表格
        self.gene_config_frame = ttk.Frame(config_frame)
        self.gene_config_frame.grid(row=1, column=0, columnspan=4, padx=5, pady=5, sticky="we")
        
        # 亲本配置部分 - 先初始化这部分
        parent_frame = ttk.LabelFrame(self.scrollable_frame, text="亲本配置")
        parent_frame.pack(fill=tk.X, padx=10, pady=10)
        
        # 亲本性别选择
        sex_frame = ttk.Frame(parent_frame)
        sex_frame.pack(fill=tk.X, padx=5, pady=5)
        
        ttk.Label(sex_frame, text="亲本1性别:").pack(side=tk.LEFT, padx=5)
        self.parent1_sex_var = tk.StringVar()
        self.parent1_sex_var.set("f")
        parent1_male = ttk.Radiobutton(sex_frame, text="雄性", variable=self.parent1_sex_var, value="m")
        parent1_male.pack(side=tk.LEFT, padx=5)
        parent1_female = ttk.Radiobutton(sex_frame, text="雌性", variable=self.parent1_sex_var, value="f")
        parent1_female.pack(side=tk.LEFT, padx=5)
        
        ttk.Label(sex_frame, text="亲本2性别:").pack(side=tk.LEFT, padx=(15, 5))
        self.parent2_sex_var = tk.StringVar()
        self.parent2_sex_var.set("m")
        parent2_male = ttk.Radiobutton(sex_frame, text="雄性", variable=self.parent2_sex_var, value="m")
        parent2_male.pack(side=tk.LEFT, padx=5)
        parent2_female = ttk.Radiobutton(sex_frame, text="雌性", variable=self.parent2_sex_var, value="f")
        parent2_female.pack(side=tk.LEFT, padx=5)
        
        # 亲本基因型表格
        self.parent_genotype_frame = ttk.Frame(parent_frame)
        self.parent_genotype_frame.pack(fill=tk.X, padx=5, pady=5)
        
        # 初始化基因配置表格
        self.update_gene_config_table()
        self.gene_count_var.trace("w", lambda *args: self.update_gene_config_table())
        
        # 计算按钮
        calc_button = ttk.Button(self.scrollable_frame, text="计算子代", command=self.run_standard_calculation)
        calc_button.pack(pady=10)
        
        # 结果展示区域
        self.result_frame = ttk.LabelFrame(self.scrollable_frame, text="计算结果")
        self.result_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # 结果文本区域
        self.result_text = scrolledtext.ScrolledText(self.result_frame, width=80, height=15, font=("Courier New", 10))
        self.result_text.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)
        self.result_text.insert(tk.END, "计算结果将显示在这里...")
        self.result_text.config(state=tk.DISABLED)
    
    def update_gene_config_table(self):
        # 清除现有内容
        for widget in self.gene_config_frame.winfo_children():
            widget.destroy()
        
        gene_count = int(self.gene_count_var.get())
        
        # 创建表头 - 增加显性类型列
        headers = ["基因", "染色体", "基因符号", "显性类型", "致死类型", "致死率"]
        for col, header in enumerate(headers):
            ttk.Label(self.gene_config_frame, text=header, font=("Arial", 9, "bold")).grid(row=0, column=col, padx=5, pady=2, sticky="w")
        
        # 创建基因配置输入
        self.gene_vars = []
        for i in range(gene_count):
            row = i + 1
            gene_vars = []
            
            # 基因标签
            ttk.Label(self.gene_config_frame, text=f"基因{i+1}").grid(row=row, column=0, padx=5, pady=2, sticky="w")
            
            # 染色体类型
            chrom_var = tk.StringVar()
            chrom_var.set("autosomal")
            chrom_frame = ttk.Frame(self.gene_config_frame)
            chrom_frame.grid(row=row, column=1, padx=5, pady=2, sticky="w")
            autosomal = ttk.Radiobutton(chrom_frame, text="常染色体", variable=chrom_var, value="autosomal")
            autosomal.pack(side=tk.LEFT)
            x_linked = ttk.Radiobutton(chrom_frame, text="X染色体", variable=chrom_var, value="x_linked")
            x_linked.pack(side=tk.LEFT)
            gene_vars.append(chrom_var)
            
            # 基因符号
            symbol_var = tk.StringVar()
            symbol_var.set(chr(65+i))  # A, B, ...
            ttk.Entry(self.gene_config_frame, textvariable=symbol_var, width=6).grid(row=row, column=2, padx=5, pady=2, sticky="w")
            gene_vars.append(symbol_var)
            
            # 显性类型 - 新增选项
            dominance_var = tk.StringVar()
            dominance_var.set("complete")
            dominance_frame = ttk.Frame(self.gene_config_frame)
            dominance_frame.grid(row=row, column=3, padx=5, pady=2, sticky="w")
            ttk.Radiobutton(dominance_frame, text="完全显性", variable=dominance_var, value="complete").pack(side=tk.LEFT)
            ttk.Radiobutton(dominance_frame, text="不完全显性", variable=dominance_var, value="incomplete").pack(side=tk.LEFT)
            ttk.Radiobutton(dominance_frame, text="共显性", variable=dominance_var, value="codominant").pack(side=tk.LEFT)
            gene_vars.append(dominance_var)
            
            # 致死类型
            lethal_var = tk.StringVar()
            lethal_var.set("none")
            lethal_frame = ttk.Frame(self.gene_config_frame)
            lethal_frame.grid(row=row, column=4, padx=5, pady=2, sticky="w")
            ttk.Radiobutton(lethal_frame, text="无", variable=lethal_var, value="none").pack(side=tk.LEFT)
            ttk.Radiobutton(lethal_frame, text="显性", variable=lethal_var, value="dominant").pack(side=tk.LEFT)
            ttk.Radiobutton(lethal_frame, text="隐性", variable=lethal_var, value="recessive").pack(side=tk.LEFT)
            gene_vars.append(lethal_var)
            
            # 致死率
            lethality_var = tk.StringVar()
            lethality_var.set("100")
            lethality_frame = ttk.Frame(self.gene_config_frame)
            lethality_frame.grid(row=row, column=5, padx=5, pady=2, sticky="w")
            ttk.Entry(lethality_frame, textvariable=lethality_var, width=4).pack(side=tk.LEFT)
            ttk.Label(lethality_frame, text="%").pack(side=tk.LEFT)
            gene_vars.append(lethality_var)
            
            self.gene_vars.append(gene_vars)
        
        # 连锁配置
        if gene_count == 2:
            link_frame = ttk.Frame(self.gene_config_frame)
            link_frame.grid(row=gene_count+1, column=0, columnspan=6, padx=5, pady=5, sticky="w")
            
            ttk.Label(link_frame, text="基因连锁:").pack(side=tk.LEFT)
            self.link_var = tk.StringVar()
            self.link_var.set("no")
            ttk.Radiobutton(link_frame, text="无", variable=self.link_var, value="no").pack(side=tk.LEFT, padx=5)
            ttk.Radiobutton(link_frame, text="有", variable=self.link_var, value="yes").pack(side=tk.LEFT, padx=5)
            
            ttk.Label(link_frame, text="重组率:").pack(side=tk.LEFT, padx=(10, 0))
            self.recombination_var = tk.StringVar()
            self.recombination_var.set("50")
            ttk.Entry(link_frame, textvariable=self.recombination_var, width=4).pack(side=tk.LEFT)
            ttk.Label(link_frame, text="%").pack(side=tk.LEFT)
        
        # 更新亲本基因型表格
        self.update_parent_genotype_table()
    
    def update_parent_genotype_table(self):
        # 清除现有内容
        for widget in self.parent_genotype_frame.winfo_children():
            widget.destroy()
        
        gene_count = int(self.gene_count_var.get())
        
        # 创建表头
        headers = ["基因", "亲本1基因型", "亲本2基因型"]
        for col, header in enumerate(headers):
            ttk.Label(self.parent_genotype_frame, text=header, font=("Arial", 9, "bold")).grid(row=0, column=col, padx=5, pady=2, sticky="w")
        
        # 创建基因型输入
        self.genotype_vars = []
        for i in range(gene_count):
            row = i + 1
            genotype_vars = []
            
            # 基因标签
            ttk.Label(self.parent_genotype_frame, text=f"基因{i+1}").grid(row=row, column=0, padx=5, pady=2, sticky="w")
            
            # 亲本1基因型
            parent1_var = tk.StringVar()
            parent1_var.set("Aa")
            ttk.Entry(self.parent_genotype_frame, textvariable=parent1_var, width=12).grid(row=row, column=1, padx=5, pady=2, sticky="w")
            genotype_vars.append(parent1_var)
            
            # 亲本2基因型
            parent2_var = tk.StringVar()
            parent2_var.set("Aa")
            ttk.Entry(self.parent_genotype_frame, textvariable=parent2_var, width=12).grid(row=row, column=2, padx=5, pady=2, sticky="w")
            genotype_vars.append(parent2_var)
            
            self.genotype_vars.append(genotype_vars)
    
    def run_standard_calculation(self):
        self.status_var.set("计算中...")
        self.root.update()
        
        try:
            # 获取基因配置
            gene_count = int(self.gene_count_var.get())
            calculator = GeneticCalculator()
            
            # 添加基因
            for i in range(gene_count):
                chrom = self.gene_vars[i][0].get()
                symbol = self.gene_vars[i][1].get()
                gene = calculator.add_gene(chrom, symbol)
                
                # 设置显性类型
                dominance_type = self.gene_vars[i][2].get()
                gene.dominance_type = dominance_type
                
                # 设置致死信息
                lethal_type = self.gene_vars[i][3].get()
                if lethal_type != "none":
                    gene.homozygous_lethal = True
                    gene.lethality_type = lethal_type
                    
                    lethality_rate = self.gene_vars[i][4].get()
                    try:
                        lethality_rate = float(lethality_rate) / 100.0
                        if lethality_rate < 0 or lethality_rate > 1:
                            lethality_rate = 1.0
                        else:
                            lethality_rate = lethality_rate
                    except:
                        lethality_rate = 1.0
                    gene.lethality_rate = lethality_rate
            
            # 设置连锁
            if gene_count == 2 and self.link_var.get() == "yes":
                recombination_rate = 0.5
                try:
                    rate = self.recombination_var.get()
                    recombination_rate = float(rate) / 100.0
                    if recombination_rate < 0 or recombination_rate > 0.5:
                        recombination_rate = 0.5
                except:
                    recombination_rate = 0.5
                calculator.set_linkage(1, 2, recombination_rate)
            
            # 获取亲本基因型
            parent1_genotypes = {}
            parent2_genotypes = {}
            
            for i in range(gene_count):
                gene_id = i + 1
                parent1_genotype = self.genotype_vars[i][0].get()
                parent2_genotype = self.genotype_vars[i][1].get()
                
                # 处理X染色体基因的特殊格式
                if calculator.genes[i].chromosome == 'x_linked':
                    if self.parent1_sex_var.get() == 'm':
                        if 'Y' not in parent1_genotype:
                            parent1_genotype += " Y"
                    else:
                        if len(parent1_genotype) == 2 and ' ' not in parent1_genotype:
                            parent1_genotype = parent1_genotype[0] + ' ' + parent1_genotype[1]
                
                    if self.parent2_sex_var.get() == 'm':
                        if 'Y' not in parent2_genotype:
                            parent2_genotype += " Y"
                    else:
                        if len(parent2_genotype) == 2 and ' ' not in parent2_genotype:
                            parent2_genotype = parent2_genotype[0] + ' ' + parent2_genotype[1]
                
                parent1_genotypes[gene_id] = parent1_genotype
                parent2_genotypes[gene_id] = parent2_genotype
            
            # 计算子代
            (phenotypes, phenotype_counts, phenotype_ratio, 
             offspring_details, genotype_ratio, unique_genotypes, genotype_counts, lethal_count) = calculator.calculate_offspring_ratio(
                parent1_genotypes, 
                parent2_genotypes,
                parent1_is_male=(self.parent1_sex_var.get() == 'm'),
                parent2_is_male=(self.parent2_sex_var.get() == 'm')
            )
            
            # 显示结果
            self.result_text.config(state=tk.NORMAL)
            self.result_text.delete(1.0, tk.END)
            
            self.result_text.insert(tk.END, "=== 计算结果 ===\n\n")
            
            # 显示致死信息
            if lethal_count > 0:
                self.result_text.insert(tk.END, f"致死个体数量: {lethal_count}\n\n")
            
            # 显示表型比例
            self.result_text.insert(tk.END, "表型分离比:\n")
            for i, phenotype in enumerate(phenotypes):
                count = phenotype_counts[i]
                self.result_text.insert(tk.END, f"  {phenotype}: {count}\n")
            self.result_text.insert(tk.END, f"最简比例: {phenotype_ratio}\n\n")
            
            # 显示基因型比例
            self.result_text.insert(tk.END, "基因型比例:\n")
            for i, genotype in enumerate(unique_genotypes):
                count = genotype_counts[i]
                self.result_text.insert(tk.END, f"  {genotype}: {count}\n")
            self.result_text.insert(tk.END, f"最简比例: {genotype_ratio}\n\n")
            
            # 显示子代详细信息
            if len(offspring_details) > 0:
                self.result_text.insert(tk.END, "子代详细信息:\n")
                for i, offspring in enumerate(offspring_details):
                    self.result_text.insert(tk.END, f"子代{i+1}: 基因型={offspring['genotype']}, 表型={offspring['phenotype']}\n")
            else:
                self.result_text.insert(tk.END, "未生成任何子代，请检查输入是否正确")
            
            self.result_text.config(state=tk.DISABLED)
            self.status_var.set("计算完成")
            
        except Exception as e:
            self.status_var.set(f"错误: {str(e)}")
            messagebox.showerror("计算错误", f"发生错误: {str(e)}")
    
    def setup_epistasis_calculator(self):
        # 创建滚动区域
        canvas = tk.Canvas(self.epistasis_frame)
        scrollbar = ttk.Scrollbar(self.epistasis_frame, orient="vertical", command=canvas.yview)
        self.epi_scrollable_frame = ttk.Frame(canvas)
        
        self.epi_scrollable_frame.bind(
            "<Configure>",
            lambda e: canvas.configure(scrollregion=canvas.bbox("all"))
        )
        
        canvas.create_window((0, 0), window=self.epi_scrollable_frame, anchor="nw")
        canvas.configure(yscrollcommand=scrollbar.set)
        
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        
        # 表型映射配置
        mapping_frame = ttk.LabelFrame(self.epi_scrollable_frame, text="表型映射配置")
        mapping_frame.pack(fill=tk.X, padx=10, pady=10)
        
        # 说明
        ttk.Label(mapping_frame, text="请设置不同基因组合对应的表型:").pack(anchor="w", padx=5, pady=5)
        ttk.Label(mapping_frame, text="显性纯合(AA)和显性杂合(Aa)表型相同时只需输入一次", font=("Arial", 9)).pack(anchor="w", padx=5, pady=2)
        
        # 表型映射输入
        self.phenotype_vars = {}
        
        genotype_groups = [
            ("A_B_", "所有显性表型 (A_B_)"),
            ("aaB_", "aaB_ 表型"),
            ("A_bb", "A_bb 表型"),
            ("aabb", "aabb 表型")
        ]
        
        for group, description in genotype_groups:
            frame = ttk.Frame(mapping_frame)
            frame.pack(fill=tk.X, padx=5, pady=2)
            
            ttk.Label(frame, text=f"{description}:").pack(side=tk.LEFT)
            var = tk.StringVar()
            var.set("红色" if group == "A_B_" else "紫色" if group == "aaB_" else "粉色" if group == "A_bb" else "白色")
            entry = ttk.Entry(frame, textvariable=var, width=15)
            entry.pack(side=tk.LEFT, padx=5)
            
            self.phenotype_vars[group] = var
        
        # 致死基因型配置
        lethal_frame = ttk.LabelFrame(self.epi_scrollable_frame, text="致死基因型配置")
        lethal_frame.pack(fill=tk.X, padx=10, pady=10)
        
        ttk.Label(lethal_frame, text="致死基因型 (例如 aabb, 多个用逗号分隔):").pack(anchor="w", padx=5, pady=5)
        self.lethal_var = tk.StringVar()
        ttk.Entry(lethal_frame, textvariable=self.lethal_var, width=30).pack(fill=tk.X, padx=5, pady=2)
        
        # 亲本配置
        parent_frame = ttk.LabelFrame(self.epi_scrollable_frame, text="亲本配置")
        parent_frame.pack(fill=tk.X, padx=10, pady=10)
        
        ttk.Label(parent_frame, text="亲本1基因型 (例如 AABB):").pack(anchor="w", padx=5, pady=5)
        self.epi_parent1_var = tk.StringVar()
        self.epi_parent1_var.set("AaBb")
        ttk.Entry(parent_frame, textvariable=self.epi_parent1_var, width=15).pack(fill=tk.X, padx=5, pady=2)
        
        ttk.Label(parent_frame, text="亲本2基因型 (例如 aabb):").pack(anchor="w", padx=5, pady=5)
        self.epi_parent2_var = tk.StringVar()
        self.epi_parent2_var.set("AaBb")
        ttk.Entry(parent_frame, textvariable=self.epi_parent2_var, width=15).pack(fill=tk.X, padx=5, pady=2)
        
        # 计算按钮
        calc_button = ttk.Button(self.epi_scrollable_frame, text="计算子代", command=self.run_epistasis_calculation)
        calc_button.pack(pady=10)
        
        # 结果展示区域
        self.epi_result_frame = ttk.LabelFrame(self.epi_scrollable_frame, text="计算结果")
        self.epi_result_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # 结果文本区域
        self.epi_result_text = scrolledtext.ScrolledText(self.epi_result_frame, width=80, height=15, font=("Courier New", 10))
        self.epi_result_text.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)
        self.epi_result_text.insert(tk.END, "计算结果将显示在这里...")
        self.epi_result_text.config(state=tk.DISABLED)
    
    def run_epistasis_calculation(self):
        self.status_var.set("计算基因互作...")
        self.root.update()
        
        try:
            # 获取表型映射
            phenotype_map = {}
            for group, var in self.phenotype_vars.items():
                phenotype_map[group] = var.get()
            
            # 获取致死基因型
            lethal_input = self.lethal_var.get().replace(' ', '').split(',')
            lethal_genotypes = [geno for geno in lethal_input if geno]
            
            # 创建计算器
            calculator = EpistasisCalculator()
            calculator.set_phenotype_mapping(phenotype_map)
            calculator.set_lethal_genotypes(lethal_genotypes)
            
            # 获取亲本基因型
            parent1 = self.epi_parent1_var.get().replace(' ', '')
            parent2 = self.epi_parent2_var.get().replace(' ', '')
            
            # 计算子代
            ratio, phenotypes, counts, genotypes, phenotype_list, lethal_count = calculator.calculate_epistasis_ratio(parent1, parent2)
            
            # 显示结果
            self.epi_result_text.config(state=tk.NORMAL)
            self.epi_result_text.delete(1.0, tk.END)
            
            self.epi_result_text.insert(tk.END, "=== 计算结果 ===\n\n")
            
            # 显示致死信息
            if lethal_count > 0:
                self.epi_result_text.insert(tk.END, f"致死个体数量: {lethal_count}\n\n")
            
            # 显示表型比例
            self.epi_result_text.insert(tk.END, "表型分离比:\n")
            for i, phenotype in enumerate(phenotypes):
                count = counts[i]
                self.epi_result_text.insert(tk.END, f"  {phenotype}: {count}\n")
            self.epi_result_text.insert(tk.END, f"最简比例: {ratio}\n\n")
            
            # 显示子代详细信息
            if len(genotypes) > 0:
                self.epi_result_text.insert(tk.END, "子代基因型及表型:\n")
                for i, (geno, pheno) in enumerate(zip(genotypes, phenotype_list)):
                    # 确保显性基因在前（大写字母在隐性基因前）
                    gene1 = geno[:2]
                    gene2 = geno[2:]
                    
                    # 对每个基因的等位基因排序（大写字母在前）
                    sorted_gene1 = ''.join(sorted(gene1, key=lambda x: (not x.isupper(), x)))
                    sorted_gene2 = ''.join(sorted(gene2, key=lambda x: (not x.isupper(), x)))
                    
                    sorted_geno = sorted_gene1 + sorted_gene2
                    self.epi_result_text.insert(tk.END, f"子代{i+1}: {sorted_geno} → {pheno}\n")
            else:
                self.epi_result_text.insert(tk.END, "未生成任何子代，请检查输入是否正确")
            
            self.epi_result_text.config(state=tk.DISABLED)
            self.status_var.set("计算完成")
            
        except Exception as e:
            self.status_var.set(f"错误: {str(e)}")
            messagebox.showerror("计算错误", f"发生错误: {str(e)}")

    def setup_population_calculator(self):
        """设置群体遗传计算界面"""
        # 创建滚动区域
        canvas = tk.Canvas(self.population_frame)
        scrollbar = ttk.Scrollbar(self.population_frame, orient="vertical", command=canvas.yview)
        self.pop_scrollable_frame = ttk.Frame(canvas)
        
        self.pop_scrollable_frame.bind(
            "<Configure>",
            lambda e: canvas.configure(scrollregion=canvas.bbox("all"))
        )
        
        canvas.create_window((0, 0), window=self.pop_scrollable_frame, anchor="nw")
        canvas.configure(yscrollcommand=scrollbar.set)
        
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        
        # 输入方式选择
        input_method_frame = ttk.LabelFrame(self.pop_scrollable_frame, text="输入方式")
        input_method_frame.pack(fill=tk.X, padx=10, pady=10)
        
        self.pop_input_method = tk.StringVar(value="observed")
        ttk.Radiobutton(input_method_frame, text="观察基因型数量", variable=self.pop_input_method, 
                       value="observed").pack(anchor="w", padx=5, pady=2)
        ttk.Radiobutton(input_method_frame, text="等位基因频率", variable=self.pop_input_method, 
                       value="frequency").pack(anchor="w", padx=5, pady=2)
        ttk.Radiobutton(input_method_frame, text="已知隐性性状比例", variable=self.pop_input_method, 
                       value="recessive_frequency").pack(anchor="w", padx=5, pady=2)
        
        # 致死类型选择
        lethality_frame = ttk.LabelFrame(self.pop_scrollable_frame, text="致死类型")
        lethality_frame.pack(fill=tk.X, padx=10, pady=10)
        
        self.lethality_type = tk.StringVar(value="none")
        ttk.Radiobutton(lethality_frame, text="无致死", variable=self.lethality_type, value="none").pack(anchor="w", padx=5, pady=2)
        ttk.Radiobutton(lethality_frame, text="显性纯合致死 (AA致死)", variable=self.lethality_type, value="dominant").pack(anchor="w", padx=5, pady=2)
        ttk.Radiobutton(lethality_frame, text="隐性纯合致死 (aa致死)", variable=self.lethality_type, value="recessive").pack(anchor="w", padx=5, pady=2)
        
        # 观察基因型数量输入
        self.observed_frame = ttk.LabelFrame(self.pop_scrollable_frame, text="观察基因型数量")
        
        ttk.Label(self.observed_frame, text="AA (显性纯合):").grid(row=0, column=0, padx=5, pady=5, sticky="w")
        self.obs_aa_var = tk.StringVar(value="100")
        ttk.Entry(self.observed_frame, textvariable=self.obs_aa_var, width=10).grid(row=0, column=1, padx=5, pady=5)
        
        ttk.Label(self.observed_frame, text="Aa (杂合):").grid(row=1, column=0, padx=5, pady=5, sticky="w")
        self.obs_aa_hetero_var = tk.StringVar(value="200")
        ttk.Entry(self.observed_frame, textvariable=self.obs_aa_hetero_var, width=10).grid(row=1, column=1, padx=5, pady=5)
        
        ttk.Label(self.observed_frame, text="aa (隐性纯合):").grid(row=2, column=0, padx=5, pady=5, sticky="w")
        self.obs_aa_homo_var = tk.StringVar(value="100")
        ttk.Entry(self.observed_frame, textvariable=self.obs_aa_homo_var, width=10).grid(row=2, column=1, padx=5, pady=5)
        
        # 等位基因频率输入
        self.frequency_frame = ttk.LabelFrame(self.pop_scrollable_frame, text="等位基因频率")
        
        ttk.Label(self.frequency_frame, text="显性等位基因频率 (p):").grid(row=0, column=0, padx=5, pady=5, sticky="w")
        self.p_freq_var = tk.StringVar(value="0.5")
        ttk.Entry(self.frequency_frame, textvariable=self.p_freq_var, width=10).grid(row=0, column=1, padx=5, pady=5)
        
        ttk.Label(self.frequency_frame, text="种群大小:").grid(row=1, column=0, padx=5, pady=5, sticky="w")
        self.pop_size_var = tk.StringVar(value="1000")
        ttk.Entry(self.frequency_frame, textvariable=self.pop_size_var, width=10).grid(row=1, column=1, padx=5, pady=5)
        
        # 隐性性状比例输入
        self.recessive_freq_frame = ttk.LabelFrame(self.pop_scrollable_frame, text="隐性性状比例")
        
        ttk.Label(self.recessive_freq_frame, text="隐性性状频率 (aa):").grid(row=0, column=0, padx=5, pady=5, sticky="w")
        self.recessive_freq_var = tk.StringVar(value="0.16")
        ttk.Entry(self.recessive_freq_frame, textvariable=self.recessive_freq_var, width=10).grid(row=0, column=1, padx=5, pady=5)
        
        ttk.Label(self.recessive_freq_frame, text="种群大小:").grid(row=1, column=0, padx=5, pady=5, sticky="w")
        self.recessive_pop_size_var = tk.StringVar(value="1000")
        ttk.Entry(self.recessive_freq_frame, textvariable=self.recessive_pop_size_var, width=10).grid(row=1, column=1, padx=5, pady=5)
        
        # 计算按钮
        calc_button = ttk.Button(self.pop_scrollable_frame, text="计算", command=self.run_population_calculation)
        calc_button.pack(pady=10)
        
        # 结果展示区域
        self.pop_result_frame = ttk.LabelFrame(self.pop_scrollable_frame, text="计算结果")
        self.pop_result_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # 结果文本区域
        self.pop_result_text = scrolledtext.ScrolledText(self.pop_result_frame, width=80, height=15, font=("Courier New", 10))
        self.pop_result_text.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)
        self.pop_result_text.insert(tk.END, "计算结果将显示在这里...")
        self.pop_result_text.config(state=tk.DISABLED)
        
        # 初始显示/隐藏框架
        self.toggle_population_input()
        self.pop_input_method.trace("w", lambda *args: self.toggle_population_input())
    
    def toggle_population_input(self):
        """切换群体遗传计算输入方式的显示"""
        # 首先移除所有输入框架
        self.observed_frame.pack_forget()
        self.frequency_frame.pack_forget()
        self.recessive_freq_frame.pack_forget()
        
        # 根据选择重新放置输入框架
        if self.pop_input_method.get() == "observed":
            self.observed_frame.pack(fill=tk.X, padx=10, pady=5, before=self.pop_result_frame)
        elif self.pop_input_method.get() == "frequency":
            self.frequency_frame.pack(fill=tk.X, padx=10, pady=5, before=self.pop_result_frame)
        else:  # recessive_frequency
            self.recessive_freq_frame.pack(fill=tk.X, padx=10, pady=5, before=self.pop_result_frame)
    
    def run_population_calculation(self):
        """运行群体遗传计算"""
        self.status_var.set("计算群体遗传...")
        self.root.update()
        
        try:
            calculator = PopulationGeneticsCalculator()
            lethality_type = self.lethality_type.get()
            calculator.set_lethality_type(lethality_type)
            
            if self.pop_input_method.get() == "observed":
                # 从观察基因型数量计算
                obs_aa = int(self.obs_aa_var.get())
                obs_aa_hetero = int(self.obs_aa_hetero_var.get())
                obs_aa_homo = int(self.obs_aa_homo_var.get())
                
                p, q, exp_aa, exp_aa_hetero, exp_aa_homo, total = calculator.calculate_from_observed(
                    obs_aa, obs_aa_hetero, obs_aa_homo
                )
                
                # 计算等位基因频率和数量
                p_obs, q_obs, A_count, a_count = calculator.calculate_allele_frequency(
                    obs_aa, obs_aa_hetero, obs_aa_homo
                )
                
                # 卡方检验（只在无致死情况下进行）
                if lethality_type == "none":
                    chi2, is_balanced = calculator.chi_square_test(
                        obs_aa, obs_aa_hetero, obs_aa_homo,
                        exp_aa, exp_aa_hetero, exp_aa_homo
                    )
                
                # 显示结果
                self.pop_result_text.config(state=tk.NORMAL)
                self.pop_result_text.delete(1.0, tk.END)
                
                self.pop_result_text.insert(tk.END, "=== 群体遗传计算结果 ===\n\n")
                self.pop_result_text.insert(tk.END, f"致死类型: {'无' if lethality_type == 'none' else '显性纯合致死 (AA致死)' if lethality_type == 'dominant' else '隐性纯合致死 (aa致死)'}\n")
                self.pop_result_text.insert(tk.END, f"种群大小: {total}\n\n")
                
                self.pop_result_text.insert(tk.END, "观察基因型数量:\n")
                self.pop_result_text.insert(tk.END, f"  AA (显性纯合): {obs_aa}\n")
                self.pop_result_text.insert(tk.END, f"  Aa (杂合): {obs_aa_hetero}\n")
                self.pop_result_text.insert(tk.END, f"  aa (隐性纯合): {obs_aa_homo}\n\n")
                
                self.pop_result_text.insert(tk.END, "等位基因频率和数量:\n")
                self.pop_result_text.insert(tk.END, f"  显性等位基因 (A) 频率 p: {p_obs:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  隐性等位基因 (a) 频率 q: {q_obs:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  显性等位基因 (A) 数量: {A_count}\n")
                self.pop_result_text.insert(tk.END, f"  隐性等位基因 (a) 数量: {a_count}\n")
                self.pop_result_text.insert(tk.END, f"  p + q = {p_obs+q_obs:.1f}\n\n")
                
                self.pop_result_text.insert(tk.END, "哈代-温伯格平衡预期基因型频率:\n")
                self.pop_result_text.insert(tk.END, f"  AA 频率: p² = {p*p:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  Aa 频率: 2pq = {2*p*q:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  aa 频率: q² = {q*q:.4f}\n\n")
                
                self.pop_result_text.insert(tk.END, "哈代-温伯格平衡预期基因型数量:\n")
                self.pop_result_text.insert(tk.END, f"  AA 数量: {exp_aa:.1f}\n")
                self.pop_result_text.insert(tk.END, f"  Aa 数量: {exp_aa_hetero:.1f}\n")
                self.pop_result_text.insert(tk.END, f"  aa 数量: {exp_aa_homo:.1f}\n\n")
                
                # 只在无致死情况下显示卡方检验结果
                if lethality_type == "none":
                    self.pop_result_text.insert(tk.END, "卡方检验结果:\n")
                    self.pop_result_text.insert(tk.END, f"  卡方值: {chi2:.4f}\n")
                    if is_balanced:
                        self.pop_result_text.insert(tk.END, "  结论: 群体处于哈代-温伯格平衡 (p > 0.05)\n")
                    else:
                        self.pop_result_text.insert(tk.END, "  结论: 群体偏离哈代-温伯格平衡 (p < 0.05)\n")
                else:
                    self.pop_result_text.insert(tk.END, "注意: 由于存在致死基因型，卡方检验不适用\n")
                
            elif self.pop_input_method.get() == "frequency":
                # 从等位基因频率计算
                p = float(self.p_freq_var.get())
                if p < 0 or p > 1:
                    raise ValueError("等位基因频率必须在0到1之间")
                
                pop_size = int(self.pop_size_var.get())
                
                q, exp_aa, exp_aa_hetero, exp_aa_homo = calculator.calculate_from_allele_frequency(p, pop_size)
                
                # 显示结果
                self.pop_result_text.config(state=tk.NORMAL)
                self.pop_result_text.delete(1.0, tk.END)
                
                self.pop_result_text.insert(tk.END, "=== 群体遗传计算结果 ===\n\n")
                self.pop_result_text.insert(tk.END, f"致死类型: {'无' if lethality_type == 'none' else '显性纯合致死 (AA致死)' if lethality_type == 'dominant' else '隐性纯合致死 (aa致死)'}\n")
                self.pop_result_text.insert(tk.END, f"种群大小: {pop_size}\n\n")
                
                self.pop_result_text.insert(tk.END, "等位基因频率:\n")
                self.pop_result_text.insert(tk.END, f"  显性等位基因 (A) 频率 p: {p:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  隐性等位基因 (a) 频率 q: {1-p:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  p + q = {p+(1-p):.1f}\n\n")
                
                self.pop_result_text.insert(tk.END, "哈代-温伯格平衡预期基因型频率:\n")
                self.pop_result_text.insert(tk.END, f"  AA 频率: p² = {p*p:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  Aa 频率: 2pq = {2*p*(1-p):.4f}\n")
                self.pop_result_text.insert(tk.END, f"  aa 频率: q² = {(1-p)*(1-p):.4f}\n\n")
                
                self.pop_result_text.insert(tk.END, "哈代-温伯格平衡预期基因型数量:\n")
                self.pop_result_text.insert(tk.END, f"  AA 数量: {exp_aa:.1f}\n")
                self.pop_result_text.insert(tk.END, f"  Aa 数量: {exp_aa_hetero:.1f}\n")
                self.pop_result_text.insert(tk.END, f"  aa 数量: {exp_aa_homo:.1f}\n")
            
            else:  # recessive_frequency
                # 从隐性性状频率计算
                recessive_freq = float(self.recessive_freq_var.get())
                if recessive_freq < 0 or recessive_freq > 1:
                    raise ValueError("隐性性状频率必须在0到1之间")
                
                pop_size = int(self.recessive_pop_size_var.get())
                
                p, q, exp_aa, exp_aa_hetero, exp_aa_homo, total = calculator.calculate_from_recessive_trait_frequency(
                    recessive_freq, pop_size
                )
                
                # 显示结果
                self.pop_result_text.config(state=tk.NORMAL)
                self.pop_result_text.delete(1.0, tk.END)
                
                self.pop_result_text.insert(tk.END, "=== 群体遗传计算结果 ===\n\n")
                self.pop_result_text.insert(tk.END, f"输入: 隐性性状频率 = {recessive_freq:.4f}, 种群大小 = {pop_size}\n\n")
                
                self.pop_result_text.insert(tk.END, "计算结果:\n")
                self.pop_result_text.insert(tk.END, f"  隐性等位基因 (a) 频率 q: {q:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  显性等位基因 (A) 频率 p: {p:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  p + q = {p+q:.1f}\n\n")
                
                self.pop_result_text.insert(tk.END, "哈代-温伯格平衡预期基因型频率:\n")
                self.pop_result_text.insert(tk.END, f"  AA 频率: p² = {p*p:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  Aa 频率: 2pq = {2*p*q:.4f}\n")
                self.pop_result_text.insert(tk.END, f"  aa 频率: q² = {q*q:.4f}\n\n")
                
                self.pop_result_text.insert(tk.END, "哈代-温伯格平衡预期基因型数量:\n")
                self.pop_result_text.insert(tk.END, f"  AA 数量: {exp_aa:.1f}\n")
                self.pop_result_text.insert(tk.END, f"  Aa 数量: {exp_aa_hetero:.1f}\n")
                self.pop_result_text.insert(tk.END, f"  aa 数量: {exp_aa_homo:.1f}\n")
                
                # 示例题目解答
                self.pop_result_text.insert(tk.END, "\n=== 示例题目解答 ===\n")
                self.pop_result_text.insert(tk.END, f"题目: 隐性性状占{recessive_freq*100:.1f}%，求AA和Aa基因型出现的概率\n")
                self.pop_result_text.insert(tk.END, f"解答: AA概率 = p² = {p*p:.4f} = {p*p*100:.2f}%\n")
                self.pop_result_text.insert(tk.END, f"      Aa概率 = 2pq = {2*p*q:.4f} = {2*p*q*100:.2f}%\n")
                self.pop_result_text.insert(tk.END, f"      aa概率 = q² = {q*q:.4f} = {q*q*100:.2f}%\n")
            
            self.pop_result_text.config(state=tk.DISABLED)
            self.status_var.set("计算完成")
            
        except Exception as e:
            self.status_var.set(f"错误: {str(e)}")
            messagebox.showerror("计算错误", f"发生错误: {str(e)}")


if __name__ == "__main__":
    root = tk.Tk()
    app = GeneticCalculatorApp(root)
    root.mainloop()
